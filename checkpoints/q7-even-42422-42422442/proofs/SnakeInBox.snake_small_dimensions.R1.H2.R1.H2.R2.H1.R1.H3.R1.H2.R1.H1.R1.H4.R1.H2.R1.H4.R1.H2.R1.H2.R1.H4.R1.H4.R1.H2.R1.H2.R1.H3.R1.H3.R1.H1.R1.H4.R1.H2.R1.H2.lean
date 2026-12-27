import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 57349) (lf 57349)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906611405) (lf 1130484879860072462) (lf 15906611405) (lf 15906611405)) (node (lf 16712016101) (lf 891794094777827348) (lf 16712016101) (lf 16712016101))) (node (node (lf 909820592747806859) (lf 3195235) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1130538758749208632) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946225) (lf 8707800042780114944038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087519248516) (lf 2031683) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1126004373065187498) (lf 9371954891426951331886) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 614427) (lf 1071931485487235080) (lf 614427) (lf 614427)) (node (lf 140204444672243) (lf 9076897092324469669996) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10847144912193109418018) (lf 1144037459110920259) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217785703672605851654) (lf 9371900864724097204300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 936825693676109836) (lf 1925349) (lf 1925349)) (lf 8523849841))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 117660629778496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 137998641790996) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 7674584207470803320854) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707914) (lf 3277173) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957927) (lf 9298077833243826683932) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 1130533263338471512) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192107217) (lf 1044949469739221040) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286173) (lf 1144000075715338268) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1135043457619820596) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 8707800026287440527368) (lf 6241820749) (lf 6241820749)) (lf 9372063017957968363702)) (node (node (lf 15637880999) (lf 109961632350236) (lf 15637880999) (lf 15637880999)) (node (lf 57730333810761) (lf 1135043459767304276) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 8560226075896518934540) (lf 7852564517) (lf 7852564517)) (lf 3285391))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 117661435084876) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 90168208261156) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 9076861016248450646038) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288440841) (lf 3408255) (lf 3288440841) (lf 3288440841)) (node (lf 1405158271937331252) (lf 8265006130714777223212) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 6789032397843495747592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 8781587028970692018232) (lf 16309182643) (lf 16309182643))) (node (node (lf 122058542596238) (lf 1135006073083625524) (lf 122058542596238) (lf 122058542596238)) (node (lf 17114341567) (lf 1117002671636152384) (lf 17114341567) (lf 17114341567)) (node (lf 9298167940976408625308) (lf 7969633027961332547596) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1121531563521933496)) (node (node (lf 11745468587) (lf 11543363628) (lf 11745468587) (lf 11745468587)) (node (lf 14027399305) (lf 1144052860461236348) (lf 14027399305) (lf 14027399305)) (node (lf 7449927751) (lf 6789140487533087719438) (lf 7449927751) (lf 7449927751)) (lf 3408145))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 138001057775664) (lf 16309182611) (lf 16309182611)) (node (lf 110620845065368920025317422) (lf 7674674287159932289060) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 7305586267904576503816) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104933028021) (lf 8560262142076933308496) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773348927599370608674) (lf 109956397858883) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14295867593) (lf 1117015865775882304) (lf 14295867593) (lf 14295867593)) (node (lf 123710025179345) (lf 6125057699778824273932) (lf 123710025179345) (lf 123710025179345)) (lf 8389566525)) (node (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052440094493458444) (lf 1130484879725854732) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908841) (lf 7674737325460087685134) (lf 1908841) (lf 1908841)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 61026184060943) (lf 12214452278) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523139655) (lf 1130493675953225742) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145161) (lf 7674737328758622568468) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167620109) (lf 3211625) (lf 5167620109) (lf 5167620109)) (node (lf 9002857884217955877012) (lf 9297933718055750565916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 1130531063107223622) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584210993) (lf 891813885987192880) (lf 7584210993) (lf 7584210993))) (node (node (lf 1252047976952643590) (lf 17046683715) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362575901) (lf 9372080992216517935150) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 7674674271766769500168) (lf 1810635) (lf 1810635)) (lf 140204444672215)) (node (node (lf 11745419399) (lf 1144046255204073539) (lf 11745419399) (lf 11745419399)) (node (lf 126458200129735) (lf 1117024662674341964) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990887) (lf 1071933684510490636) (lf 1990887) (lf 1990887)) (lf 8523751489))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 138551351017536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 1130538756333289492) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792233005) (lf 891795194289455126) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239495) (lf 3277175) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669463) (lf 1117010365801742364) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1130533264412213352) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124990184) (lf 1062968266563715120) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85837127663780156267462668) (lf 954857684640227372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 9371846809433940754486) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 8707836055084459556872) (lf 6241755165) (lf 6241755165)) (lf 9372058511608756486326)) (node (node (lf 15637717129) (lf 117658213859356) (lf 15637717129) (lf 15637717129)) (node (lf 14027399367) (lf 9371954913417183887446) (lf 14027399367) (lf 14027399367)) (node (lf 15638241445) (lf 8707836057283482812428) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 137999849750566) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127393965) (lf 7674593222366639472676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225005487863463944) (lf 3211649) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 106115288719541) (lf 900814488709169196) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 8559919828922833928200) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 7969930297422576746566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075613) (lf 954868679756505152) (lf 15101075613) (lf 15101075613)) (node (lf 1564847) (lf 8265060184905422045248) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 6051198665889813790732) (lf 6376054863) (lf 6376054863)) (lf 1121530463204868280)) (node (node (lf 15772016811) (lf 131952938975276) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 1130494775062216712) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 8560027918612425900046) (lf 6912794663) (lf 6912794663)) (lf 3358995))) (node (node (node (lf 1188989884648439812) (lf 3391835) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337364) (lf 16644751446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262711230546) (lf 138004279394352) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192058031) (lf 7969930278730879074340) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004465157) (lf 13690830915) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 8855256906177794457646) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 7674584199774221926408) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461525) (lf 8707908152260916215888) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11611185285) (lf 117653516173379) (lf 11611185285) (lf 11611185285)) (node (lf 15369576581) (lf 9372026958916594040896) (lf 15369576581) (lf 15369576581)) (node (lf 15101305049) (lf 7969732107153134878732) (lf 15101305049) (lf 15101305049)) (lf 1139548161054572732)) (node (node (lf 90673421238059478307602444) (lf 139649654702126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 76974068727820) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621353597059760200) (lf 8560226076996030562318) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 91277957880799342247591950) (lf 131953610063926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523106831) (lf 1130512367651176462) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133265261412394) (lf 8560226080294565445652) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 7896026204447548293148) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130538759688732742) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695729) (lf 936857579513495600) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429642899) (lf 85767142006812) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 1116998272784269364) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 7674737322161552801800) (lf 2056415) (lf 2056415)) (lf 136905775308983)) (node (node (lf 100617059360903) (lf 139654620758083) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200121478) (lf 1144031961552699470) (lf 126458200121478) (lf 126458200121478)) (node (lf 1990819) (lf 7674674273965792755724) (lf 1990819) (lf 1990819)) (lf 8389402689))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688749) (lf 117661166649416) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965263) (lf 1130512368188047382) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639757) (lf 7674737329858134196246) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 7379481350381815316524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1130537662727225452) (lf 122609976533143) (lf 122609976533143)) (node (lf 132506990739664) (lf 1071986461069115440) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12684861581) (lf 1144008871808360492) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 1117015865104793654) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 9003074032256896827400) (lf 16980386013) (lf 16980386013)) (lf 136905775456473)) (node (node (lf 127554490237064) (lf 138548935098396) (lf 127554490237064) (lf 127554490237064)) (node (lf 119311039013063) (lf 1144050659156279382) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007269) (lf 9076861010750892507148) (lf 2007269) (lf 2007269)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 16107044942) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 1130522264866586662) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 891802890870849572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1117004869317263404) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054346977352) (lf 6789041405042750504968) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104933028083) (lf 9002947965552190685254) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351843) (lf 1080969474624847936) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 1080969471202017344) (lf 4362543153) (lf 4362543153)) (node (lf 17114603743) (lf 8559955859918876213260) (lf 17114603743) (lf 17114603743)) (lf 1007723)) (node (node (lf 59926672416811) (lf 98967723868206) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 1130517864806744072) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 747675606690611214) (lf 15638257831) (lf 15638257831)) (lf 3277079))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 16644833376) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368595) (lf 138005219033136) (lf 14564368595) (lf 14564368595)) (node (lf 1144046262788374758) (lf 9002947946860493013028) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 1117015867454554312) (lf 7674593206973476683784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9298276040563618513076) (lf 9076861048134287851600) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413499013) (lf 1144030862041055299) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554317000) (lf 1144024264971239496) (lf 125358554317000) (lf 125358554317000)) (node (lf 843877) (lf 747674507178983436) (lf 843877) (lf 843877)) (lf 8523800687)) (node (node (lf 130303739076749) (lf 112162266251316) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480331) (lf 1130517865075179532) (lf 15906480331) (lf 15906480331)) (node (lf 132506789404873) (lf 9076770939857856561166) (lf 132506789404873) (lf 132506789404873)) (lf 3391789)))) (node (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 109964048269376) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 1130534357884059662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 9076861015148939018260) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 1116998271173656604) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 1130534362313244752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129454063665) (lf 1071965570347876400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870385950048390) (lf 1080949679992627228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 1135006070466002996) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 9002902895471056437256) (lf 6510321749) (lf 6510321749)) (lf 140204310323415)) (node (node (lf 12416508069) (lf 95667980976156) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 136355548889166) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 8560181039900245147660) (lf 7852597349) (lf 7852597349)) (lf 3162371))) (node (node (node (lf 1220741) (lf 3391821) (lf 1220741) (lf 1220741)) (node (lf 4362477613) (lf 138551887888456) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 1130534358420930582) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823949) (lf 8781587010278994346006) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435940877) (lf 3506557) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 9371756731943835041836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1130538762775740532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 8560181064089500958776) (lf 16443662547) (lf 16443662547))) (node (node (lf 1564823) (lf 954862082686738484) (lf 1564823) (lf 1564823)) (node (lf 8523341871) (lf 1144050657008795702) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 639588116121894924) (lf 14832803997) (lf 14832803997)) (lf 136905641238713)) (node (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1144050659827368032) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 7969669057857863204878) (lf 7449944167) (lf 7449944167)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 117661971955796) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1130537658029604902) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 1062939679261065252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 9298167914032467279916) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043093) (lf 7674512142180183867400) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664576181) (lf 8707908146763358076998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 8265105220901695832128) (lf 106115624304824) (lf 106115624304824)) (node (lf 2089183) (lf 675616913140924428) (lf 2089183) (lf 2089183)) (lf 2056427)) (node (node (lf 33538393350181) (lf 112161863598126) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 1130534357481406472) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1062927584633159694) (lf 16577781959) (lf 16577781959)) (lf 3440925))) (node (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 138554572243056) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449557) (lf 1130531062167699512) (lf 16443449557) (lf 16443449557)) (node (lf 1144045712696983726) (lf 8781695104366632828964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 810733704834072708) (lf 16107462768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 9371909855430677545006) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 936823494652854280) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 8781713156148537688168) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368103) (lf 1144031961552699459) (lf 1368103) (lf 1368103)) (node (lf 125358554316932) (lf 1135043458961997896) (lf 125358554316932) (lf 125358554316932)) (node (lf 843843) (lf 8560036924712169029644) (lf 843843) (lf 843843)) (lf 1148555360443678910)) (node (node (lf 1062952877763674252) (lf 123157382692916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027432077) (lf 1130533258238197772) (lf 14027432077) (lf 14027432077)) (node (lf 15638257865) (lf 6125057704176870785044) (lf 15638257865) (lf 15638257865)) (lf 3359023))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 34637904994343) (lf 105565330604086) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832738445) (lf 1130485979371716622) (lf 14832738445) (lf 14832738445)) (node (lf 15638241481) (lf 972858889278455828) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 7379472334386467536924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 1130517868967493702) (lf 16443416725) (lf 16443416725)) (node (lf 7584211049) (lf 8707836071577133973542) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1117024660661076014) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1098953083654111240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775538391)) (node (node (lf 10847144907794593103878) (lf 136355549306992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 1117010369022967884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 972854491231944716) (lf 1990885) (lf 1990885)) (lf 8523849825))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 123158187999296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412365) (lf 1130504671472320532) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930605) (lf 747680004737122326) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707908) (lf 3342709) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669491) (lf 136349911466012) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 1130534362850115672) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074449) (lf 1062963868517138480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478020865789331144716) (lf 810742495423397932) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 8781587002582412951560) (lf 8389369941) (lf 8389369941)) (lf 9372063017957968232630)) (node (node (lf 15637733513) (lf 112160655638556) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852041) (lf 1144050659022061652) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 3691405331) (lf 123158993305676) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 137999715532836) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 747687701318516772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435924489) (lf 3441023) (lf 5435924489) (lf 5435924489)) (node (lf 171527639580724) (lf 1116998272247398444) (lf 171527639580724) (lf 171527639580724)) (node (lf 1777753) (lf 7305541231908302716936) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 9076734934150581715000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581213) (lf 1144013269854871604) (lf 1581213) (lf 1581213)) (node (lf 12819292335) (lf 918839882334961728) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 8559928838321111941132) (lf 6510338135) (lf 6510338135)) (lf 1121531563521802424)) (node (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1130480481410842632) (lf 15638143177) (lf 15638143177)) (node (lf 7449927719) (lf 7305649321597894688782) (lf 7449927719) (lf 7449927719)) (lf 3457297))) (node (node (node (lf 13355901063) (lf 3293529) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 138001997414448) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140203907735787) (lf 7674737337554715590692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 945853788350218387) (lf 13423108168) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499739) (lf 7379517380278345973806) (lf 499739) (lf 499739)) (node (lf 136904298930389) (lf 7674521149379438624776) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641205973) (lf 8707836094666878156880) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348923200854310916) (lf 954875276826345539) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369609417) (lf 9298167925027583557696) (lf 15369609417) (lf 15369609417)) (node (lf 15101321433) (lf 738667307924226060) (lf 15101321433) (lf 15101321433)) (lf 114852565098911132447113276)) (node (node (lf 90671650296583557193433100) (lf 131953073193006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 1130485979237498892) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282160193960349040712) (lf 7969885230639977381902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 1130494775464869902) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712016073) (lf 8560181044298291658772) (lf 16712016073) (lf 16712016073))) (node (node (lf 5167751181) (lf 3228009) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424645268) (lf 7896017197248293535772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1130533262130511942) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856716849) (lf 936849882931986480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777044238822162438) (lf 774704902311346204) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389140541) (lf 7896026217641687826484) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 8560117987306438590472) (lf 2056413) (lf 2056413)) (lf 140204444672183)) (node (node (lf 15503581351) (lf 138555109433468) (lf 15503581351) (lf 15503581351)) (node (lf 117661167575174) (lf 1135043459230433356) (lf 117661167575174) (lf 117661167575174)) (node (lf 1892515) (lf 1098955282677366796) (lf 1892515) (lf 1892515)) (lf 8523620417))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 139650862661696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 1130494776001740822) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091627) (lf 936831191234248726) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723143) (lf 3309943) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 9371909845535072895004) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 1130534363923857512) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 1108004263508508720) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537312397) (lf 1080958476085649452) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 136351656296502) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 8707908112678497615880) (lf 8389369885) (lf 8389369885)) (lf 136905775554793)) (node (node (lf 15637880969) (lf 123155772080156) (lf 15637880969) (lf 15637880969)) (node (lf 14564270279) (lf 1117024663345430614) (lf 14564270279) (lf 14564270279)) (node (lf 16443613413) (lf 9076770938758344933388) (lf 16443613413) (lf 16443613413)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3539279) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 139651667968076) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 1130504672680280102) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368016167116) (lf 8560036937906308562980) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225023082331226124) (lf 3244417) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12416639157) (lf 8855337969871575646252) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 8707493781512778776584) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781798452) (lf 8560226107782356140102) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15033958556) (lf 963875879145463872) (lf 15033958556) (lf 15033958556)) (node (lf 17114325167) (lf 1117004870659440704) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 666609713886167052) (lf 8523604055) (lf 8523604055)) (lf 1024123)) (node (node (lf 8633859947400709554314) (lf 16644407340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 137997836484616) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 8781388847497343172622) (lf 16040927463) (lf 16040927463)) (lf 3195157))) (node (node (node (lf 13490004103) (lf 3473755) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025196665124454420) (lf 138552827412566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544200349672429731860) (lf 138004547862576) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140203907735727) (lf 8560226089090658467876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 639043) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1116992774823395374) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117015867454570708) (lf 8707601867903835865096) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104664461493) (lf 8781695128555888640080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15369347237) (lf 963886874261880899) (lf 15369347237) (lf 15369347237)) (node (lf 15369674957) (lf 1135043458425126976) (lf 15369674957) (lf 15369674957)) (node (lf 15101305041) (lf 8560027917512914272268) (lf 15101305041) (lf 15101305041)) (lf 1139548160517701820)) (node (node (lf 130303739125925) (lf 100067638165556) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432139) (lf 137998104920076) (lf 14027432139) (lf 14027432139)) (node (lf 1621357445551800392) (lf 8707800029585975410702) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3260711)))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 16644489270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806735) (lf 1130517865209397262) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 8707800032884510294036) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 3506539) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 1116992773615435804) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1130522267685158992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194609) (lf 972886377069330480) (lf 7584194609) (lf 7584194609))) (node (node (lf 12282159239) (lf 954848888547205148) (lf 12282159239) (lf 12282159239)) (node (lf 4094009373) (lf 8265042163909842763828) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403)) (lf 140204310421719)) (node (node (lf 127005875364007) (lf 1144052854756982908) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1080987063388209230) (lf 1646665) (lf 1646665)) (node (lf 1089999768121016482) (lf 8560117989505461846028) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 7584096321))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 1130517865746268182) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639725) (lf 7969930271034297679894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 3219847) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 8264925065921484406828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068439) (lf 1108015258624950299) (lf 135804653068439) (lf 135804653068439)) (node (lf 1990771) (lf 1099008059235991600) (lf 1990771) (lf 1990771))) (node (node (lf 14832345229) (lf 819750800632234030) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 9371954895824997842998) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 9076861008551869251592) (lf 15101304989) (lf 15101304989)) (lf 136905775456441)) (node (node (lf 1044936279761125512) (lf 139648446742556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035271) (lf 1117024664016519264) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 6051198666989325418510) (lf 16443547813) (lf 16443547813)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 2031694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1130531060959739942) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 936838887815643172) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1117010366875484204) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346960968) (lf 7674485120582419595272) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136905641320661) (lf 9076734941847163109446) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1368227) (lf 1080969471201927232) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 136352327385152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 8707529812508821061644) (lf 1843423) (lf 1843423)) (lf 2072827)) (node (node (lf 24741897609229) (lf 100067235512366) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1130522262853320712) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 828740400520232974) (lf 16577847527) (lf 16577847527)) (lf 3326231))) (node (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702322573461) (lf 138553498501216) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 1130512370469748792) (lf 134704738771155) (lf 134704738771155)) (node (lf 1080995317913796782) (lf 9076734923155465437220) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 9371864819434403758126) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 8707610875103090622472) (lf 761931) (lf 761931)) (node (lf 9150688575524852891828) (lf 8707908156658962727000) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 116561924391044) (lf 1117015866312753224) (lf 116561924391044) (lf 116561924391044)) (node (lf 876645) (lf 7305658327697637818380) (lf 876645) (lf 876645)) (lf 115457101795695841518534718)) (node (node (lf 846771849111306380) (lf 12080234548) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980237) (lf 972854491231772684) (lf 13758980237) (lf 13758980237)) (node (lf 16175145191) (lf 8707908115977032499214) (lf 16175145191) (lf 16175145191)) (lf 3457325)))) (node (node (node (node (lf 729663413244969092) (lf 3506491) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 105015105872015) (lf 112163071557696) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364581849158054887438) (lf 1130538755930636302) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040943787) (lf 6125057705276382412822) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3457393) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633159703) (lf 7822338307344378200092) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 1130537660848177232) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7583965233) (lf 1098987168514752560) (lf 7583965233) (lf 7583965233))) (node (node (lf 237595) (lf 136350381867036) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 1144013269854961716) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9076689871766028861448) (lf 6510321741) (lf 6510321741)) (lf 140204310323383)) (node (node (lf 11208532105) (lf 98966515908636) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745223) (lf 1144046255204073550) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 8707754992490189996044) (lf 7047258149) (lf 7047258149)) (lf 3195139))) (node (node (node (lf 1351813) (lf 3457357) (lf 1351813) (lf 1351813)) (node (lf 62126769446957) (lf 139651399532616) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223433) (lf 1130537656955863062) (lf 6510223433) (lf 6510223433)) (node (lf 132507057823917) (lf 9076734915458884042774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288457225) (lf 3539325) (lf 3288457225) (lf 3288457225)) (node (lf 9076653868811560468630) (lf 7896026213243641315372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 5239505895649074839560) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 8707755016679445807160) (lf 16443662515) (lf 16443662515))) (node (node (lf 1826967) (lf 963869282075697204) (lf 1826967) (lf 1826967)) (node (lf 12953575607) (lf 7896107289032050409536) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 6789041407241773760524) (lf 16980353229) (lf 16980353229)) (lf 136905641107641)) (node (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1135043461646352496) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 9076473702282449567758) (lf 7986815079) (lf 7986815079)) (lf 3358987))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 1071946878650023972) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 1117024660526858284) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509769) (lf 8559955857719852957704) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706483601589) (lf 9076843028238220197958) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29140078338053) (lf 1135012667535679552) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 8855401031261475225664) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 7305586270103599759372) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 26941055082509) (lf 11677581358) (lf 26941055082509) (lf 26941055082509)) (node (lf 128656552321162) (lf 1130537656016338952) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577781927) (lf 7305739393590442262542) (lf 16577781927) (lf 16577781927)) (lf 3473693))) (node (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 139654083887216) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368533) (lf 1130533261190987832) (lf 14564368533) (lf 14564368533)) (node (lf 1974385) (lf 9076861023945032040484) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 16107044931) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 8855446057362144362542) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 972852292208689160) (lf 778267) (lf 778267)) (node (lf 69826975162423) (lf 9003074085033454960744) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30239724199943) (lf 136354475565152) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 1144050658216755272) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 8707610877302113878028) (lf 942147) (lf 942147)) (lf 1148555360443547838)) (node (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960662733) (lf 1130534357749841932) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803301) (lf 738671705970737172) (lf 136905372803301) (lf 136905372803301)) (lf 3408175))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 109963377180726) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 738668406630473742) (lf 15906480269) (lf 15906480269)) (node (lf 136905372803273) (lf 1062930883168043028) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1946263563) (lf 3342691) (lf 1946263563) (lf 1946263563)) (node (lf 9002857885867424759956) (lf 7895981168451274506268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 1130522267014070342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 8707908129171172032550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 9372026949020989390894) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1107960283043069960) (lf 1827037) (lf 1827037)) (lf 136905775538359)) (node (node (lf 10847144912192639614982) (lf 136355548889155) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 9371909871923351961676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 1044912086343614476) (lf 1876131) (lf 1876131)) (lf 8523849793))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 131954281152576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 1130512368053829652) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 7305658333195195957270) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3211639) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1134992876326469660) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130537661385048152) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 1071971067906097200) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164998020038606868) (lf 864785690951942188) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 1116998272918487094) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 9076734907762302648328) (lf 6241820701) (lf 6241820701)) (lf 9150697582724241866934)) (node (node (lf 12416491657) (lf 10469621788) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 8855446079352376918102) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 9076734909961325903884) (lf 16443580645) (lf 16443580645)) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3440975) (lf 4764803079) (lf 4764803079)) (node (lf 7717969971) (lf 131955086458956) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 1130517866685792292) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 6789149506826970382372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219405) (lf 3473791) (lf 5436219405) (lf 5436219405)) (node (lf 171528109367350) (lf 9298023798844391161900) (lf 171528109367350) (lf 171528109367350)) (node (lf 53332287348821) (lf 7674476113383164837896) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 8707836081472738623544) (lf 2007157) (lf 2007157))) (node (node (lf 1843357) (lf 918839882200670272) (lf 1843357) (lf 1843357)) (node (lf 1564855) (lf 7822338327135587500096) (lf 1564855) (lf 1564855)) (node (lf 6510338127) (lf 8707502790911056789516) (lf 6510338127) (lf 6510338127)) (lf 9187586568371679461560)) (node (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 1130481580922486792) (lf 14564270217) (lf 14564270217)) (node (lf 7986798663) (lf 7674584203072756809742) (lf 7986798663) (lf 7986798663)) (lf 3490065))) (node (node (node (lf 13356032135) (lf 3342681) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 123159664394326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 138002668585008) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 8560181053094384680996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 7896026214343152943150) (lf 1007677) (lf 1007677)) (node (lf 136903762026697) (lf 8707538817509052563464) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641205941) (lf 8781623070961850581072) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773348927598900822020) (lf 1080976068271767619) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758963845) (lf 1117024661869035584) (lf 13758963845) (lf 13758963845)) (node (lf 15101321425) (lf 7305649320498383061004) (lf 15101321425) (lf 15101321425)) (lf 1139548161054703836)) (node (node (lf 90673421184014633310388236) (lf 16644423726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 1130493675819008012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551800420) (lf 9076689875064563744782) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1335429) (lf 1335429)) (node (lf 91276186993368266130636814) (lf 117659958689846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232238784583) (lf 137998239137806) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052579048063176) (lf 8707754996888236507156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42334217805837) (lf 3260777) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130534361642156102) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194665) (lf 1044936275599491120) (lf 7584194665) (lf 7584194665))) (node (node (lf 1252047979033059334) (lf 864776894858919964) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 4094074925) (lf 7896071253637961613364) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 8707691939896383438856) (lf 1827027) (lf 1827027)) (lf 136905775440087)) (node (node (lf 15503646887) (lf 138555109113923) (lf 15503646887) (lf 15503646887)) (node (lf 126457260597382) (lf 1144050658485190732) (lf 126457260597382) (lf 126457260597382)) (node (lf 1990891) (lf 1107962482066325516) (lf 1990891) (lf 1990891)) (lf 8389533793))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 13422411848) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 137998776008726) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 972859988790083606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301985295) (lf 3342711) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 1117015863359963164) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 1130538761970434152) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507124990160) (lf 1062977062656868400) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12684861589) (lf 136350985904172) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808193998979228) (lf 1117010367546572854) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305045) (lf 9076842994153359736840) (lf 15101305045) (lf 15101305045)) (lf 136905775554777)) (node (node (lf 101166211170440) (lf 131951865233436) (lf 101166211170440) (lf 101166211170440)) (node (lf 15638012103) (lf 9372026971011221946454) (lf 15638012103) (lf 15638012103)) (node (lf 1941733) (lf 8707908114877520871436) (lf 1941733) (lf 1941733)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 14362001486) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 1130512369261789222) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368016167084) (lf 9002758795676143108132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023082331226120) (lf 10940022812) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 136901614297269) (lf 1117002670293975084) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549291054346977364) (lf 9076428662987640897544) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13724904574675183108148) (lf 8707800060372300988486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 2089151) (lf 963875879145553984) (lf 2089151) (lf 2089151)) (node (lf 8523604047) (lf 6789068428839538032652) (lf 8523604047) (lf 8523604047)) (lf 1040507)) (node (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1130504670667014152) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 9002749776382260445198) (lf 16577798375) (lf 16577798375)) (lf 3277077))) (node (node (node (lf 13490004101) (lf 3490139) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740197) (lf 139652339056726) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 138004682096688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 8707800041680603316260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981046450943836164) (lf 14228414548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564861) (lf 7379562416274619760686) (lf 1564861) (lf 1564861)) (node (lf 1117012018962530504) (lf 747672308155727880) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104664330421) (lf 9076843033735778336848) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12148056197) (lf 1080980466318344259) (lf 12148056197) (lf 12148056197)) (node (lf 14295867525) (lf 1144050657679884352) (lf 14295867525) (lf 14295867525)) (node (lf 15101272273) (lf 8707601870102859120652) (lf 15101272273) (lf 15101272273)) (lf 9335178535360133824700)) (node (node (lf 103915460010125) (lf 105565196386356) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 1130512367516958732) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621357445551784008) (lf 9076734911060837531662) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 138550679928886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 1130522263255973902) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 8707836061681529323540) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 7896071240443822080028) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130531063778312272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584161873) (lf 1044943972181000240) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429642887) (lf 963856087936163868) (lf 14429642887) (lf 14429642887)) (node (lf 8389107757) (lf 8855337974269622157364) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 8560181037701221892104) (lf 2056395) (lf 2056395)) (lf 140204310421687)) (node (node (lf 127005338427527) (lf 1144052852273938499) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 136354475016270) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (lf 1729451534465237088))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 62126769446959) (lf 131954818023496) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 1130522263792844822) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 8560226081394077073430) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739465) (lf 3416479) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 7527082324569524437036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1108015258960576620) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 1108015258624950320) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651824268) (lf 963865983540813870) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 1117024661197946934) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 5534662810227242549260) (lf 14832804045) (lf 14832804045)) (lf 136905775325369)) (node (node (lf 127555698213000) (lf 95669054717996) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912455614601) (lf 9372026976508780085344) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876133) (lf 6051207674188580175886) (lf 1876133) (lf 1876133)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 16912449614) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130533259983028262) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 972867685371478052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82814444134824463330082835) (lf 12080930868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 9371909854331165917228) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 8707502788712033533960) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641320629) (lf 8560262136579375169606) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1400995) (lf 136352328081472) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 7896161332227578953792) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 9002677717688710758412) (lf 17114587351) (lf 17114587351)) (lf 2089211)) (node (node (lf 59926403964965) (lf 105564793733166) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214667) (lf 1130531058946473992) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 891790796242944014) (lf 16040911047) (lf 16040911047)) (lf 3375389))) (node (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416787) (lf 1130517868027969592) (lf 16443416787) (lf 16443416787)) (node (lf 1144046262788374702) (lf 8707836070477622345764) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670533) (lf 15033720928) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 136351119425582) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 828737101985349640) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 9003074076237361938520) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229436549) (lf 1080981565829988419) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358017413252) (lf 9371954905720602493000) (lf 125358017413252) (lf 125358017413252)) (node (lf 942181) (lf 7674593209172499939340) (lf 942181) (lf 942181)) (lf 140204310388959)) (node (node (lf 1062952877763674276) (lf 116560312827956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832771277) (lf 1130522263121756172) (lf 14832771277) (lf 14832771277)) (node (lf 136904835915977) (lf 9076861011850404134926) (lf 136904835915977) (lf 136904835915977)) (lf 3506477)))) (node (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 131404458746023) (lf 12885540928) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 1130485979774369812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 738672805482364950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 3482023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855654) (lf 7896125283639350624284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 1130538760359821392) (lf 119311441748167) (lf 119311441748167)) (node (lf 111225344864161882050265136) (lf 1107994367903711280) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 221203) (lf 136349911375900) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 1117015864970575924) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 7969930263337716285448) (lf 8389402717) (lf 8389402717)) (lf 140204310192311)) (node (node (lf 15637733541) (lf 100066027552796) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964745) (lf 138555109113934) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 9076689873965052117004) (lf 7852630117) (lf 7852630117)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 7583703085) (lf 13690847308) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 1130538756467507222) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 8707836062781040951318) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435940873) (lf 3359103) (lf 5435940873) (lf 5435940873)) (node (lf 1515577) (lf 7379562415175108132908) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 5534653800828964536328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 8781541992974418231352) (lf 16577880275) (lf 16577880275))) (node (node (lf 1564815) (lf 1080962874132160564) (lf 1564815) (lf 1564815)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 7305550241306580729868) (lf 14832738461) (lf 14832738461)) (lf 136904835801273)) (node (node (lf 3020251147) (lf 109962706092076) (lf 3020251147) (lf 3020251147)) (node (lf 14564335817) (lf 1144050660901109872) (lf 14564335817) (lf 14564335817)) (node (lf 7047274567) (lf 6125057700878335901710) (lf 7047274567) (lf 7047274567)) (lf 3457291))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 131955623329876) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 101158828245019) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 1098968476816900132) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013723795) (lf 12885426211) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780468) (lf 1135043457082949676) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930391) (lf 8707529810309797806088) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028069) (lf 9003074066341757288518) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 55528894341157) (lf 1144019869408149568) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 1117010368217661504) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 7969669056758351577100) (lf 6510288977) (lf 6510288977)) (lf 8389566573)) (node (node (lf 59926672416805) (lf 116559910174766) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1130538755527983112) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 7674674275065304383502) (lf 15503777959) (lf 15503777959)) (lf 3490077))) (node (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 16913465468) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 1130534360702631992) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 936839987327270950) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087519248530) (lf 2031651) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056371) (lf 1117015864567922734) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1044909887320358920) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 9076861061328427384936) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 56628540203047) (lf 1135030262339436640) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 136353132691532) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 828739301008605196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555359906676926)) (node (node (lf 1062952877763625100) (lf 16644472884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 1130537656284774412) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145189) (lf 7674584206371291693076) (lf 16175145189) (lf 16175145189)) (lf 3457327))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 112162400469046) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 738668412469018638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712081641) (lf 1071938082557001748) (lf 16712081641) (lf 16712081641))) (node (node (lf 3020136461) (lf 3178857) (lf 3020136461) (lf 3020136461)) (node (lf 9002839869819446395028) (lf 1116987276057215004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1044943973456347206) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 9076861025044543668262) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1252030384766599174) (lf 17046986878) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4362575917) (lf 1135043457217167406) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 7305739390291907379208) (lf 1810643) (lf 1810643)) (lf 140204444672231)) (node (node (lf 12282355879) (lf 1144046257687216240) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 1117015866581188684) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 1062926485121531916) (lf 1925351) (lf 1925351)) (lf 8523751521))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 16644571200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465229) (lf 1130537656821645332) (lf 5436465229) (lf 5436465229)) (node (lf 68726792429613) (lf 828744798566744086) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154239499) (lf 3252619) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1130538760896692312) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587536) (lf 1044953867785797680) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164998020038606860) (lf 918828887084392492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 900819986267308086) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 8560262102494514708488) (lf 8389369933) (lf 8389369933)) (lf 9372063017957162926262)) (node (node (lf 15637880997) (lf 116558702215196) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745161) (lf 1117015867252277334) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908965) (lf 8560262104693537964044) (lf 1908965) (lf 1908965)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3457359) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 16644669516) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1130533259848810532) (lf 132506252353737) (lf 132506252353737)) (node (lf 130307497500845) (lf 7305658340891777351716) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5436219401) (lf 3539327) (lf 5436219401) (lf 5436219401)) (node (lf 171528109367348) (lf 7527172396562072010796) (lf 171528109367348) (lf 171528109367348)) (node (lf 48934106603593) (lf 7969624018563054534664) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329415221) (lf 9076861034940148318264) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1843393) (lf 105558351306816) (lf 1843393) (lf 1843393)) (node (lf 17114325175) (lf 7896125303430559924288) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 9002650696090946486284) (lf 8523620447) (lf 8523620447)) (lf 1121531562716496056)) (node (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 1130485978969063432) (lf 15638012041) (lf 15638012041)) (node (lf 7986798631) (lf 7969732108252646506510) (lf 7986798631) (lf 7986798631)) (lf 3522833))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 131955757547606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 138003205521456) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735783) (lf 8707755005684329529380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004465171) (lf 13691543628) (lf 29139004465171) (lf 29139004465171)) (node (lf 516139) (lf 8264961095818015064110) (lf 516139) (lf 516139)) (node (lf 136904298930377) (lf 738665108900970504) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641074869) (lf 9076770976141740277840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12148121765) (lf 1144026463994478659) (lf 12148121765) (lf 12148121765)) (node (lf 15369674953) (lf 9298239982621621616704) (lf 15369674953) (lf 15369674953)) (node (lf 123709890961617) (lf 7674584201973245181964) (lf 123709890961617) (lf 123709890961617)) (lf 1139548161054703804)) (node (node (lf 90673421238059478307651596) (lf 138550143057966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 1130494775330652172) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282160193960349040712) (lf 7969930266636251168782) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 123157516910646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 1130504671069667342) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 8781541973183208931348) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 9371756723147742019612) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1130537660177088582) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 1062950674377408560) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 918820090991370268) (lf 12282159251) (lf 12282159251)) (node (lf 4094074909) (lf 8855301945472603127860) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 9076626821371245559816) (lf 1827019) (lf 1827019)) (lf 136905775440055)) (node (node (lf 15503515783) (lf 139654621061246) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575462789254) (lf 136353803845710) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925283) (lf 7305739392490930634764) (lf 1925283) (lf 1925283)) (lf 8389533761))) (node (node (node (lf 1122437) (lf 3162439) (lf 1122437) (lf 1122437)) (node (lf 3288719405) (lf 116561655005256) (lf 3288719405) (lf 3288719405)) (node (lf 6510223439) (lf 1130504671606538262) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873069) (lf 1107967979624464406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 1117024659453116444) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1130534364192292972) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124957392) (lf 1071984262045827120) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14832345237) (lf 1135001675037114412) (lf 14832345237) (lf 14832345237)) (node (lf 4362592311) (lf 9298122883533751631926) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 8781713103371979554824) (lf 15101305037) (lf 15101305037)) (lf 136905775554745)) (node (node (lf 127555698213028) (lf 16644276252) (lf 127555698213028) (lf 127555698213028)) (node (lf 13490512009) (lf 1135043459901522006) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 9003056020057410568204) (lf 15906676901) (lf 15906676901)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 15033172046) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430984) (lf 1130517866820010022) (lf 131956429430984) (lf 131956429430984)) (node (lf 8855504637150434525356) (lf 828752495148138532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023082331209736) (lf 10469531676) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12953526455) (lf 7896125292435443646508) (lf 12953526455) (lf 12953526455)) (node (lf 1549287205854937160) (lf 639585917098639368) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724936101521842143284) (lf 8781587036667273412678) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1008911876090347584) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 7674512144379207122956) (lf 15101321431) (lf 15101321431)) (lf 1007731)) (node (node (lf 26941055131685) (lf 139649520484396) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 1130512367248523272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 9076536752677232869390) (lf 15638257863) (lf 15638257863)) (lf 3162391))) (node (node (node (lf 109960357789828) (lf 3539291) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 131956428636256) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 138005084799024) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773452463) (lf 8781587017975575740452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645083369476) (lf 14227767363) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 7896071250339426730030) (lf 1548467) (lf 1548467)) (node (lf 1117015867454570696) (lf 7305658325498614562824) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9298276040563618513108) (lf 8781713142954398154832) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15369412773) (lf 1135023662652096579) (lf 15369412773) (lf 15369412773)) (node (lf 15369609349) (lf 9372081002112122585152) (lf 15369609349) (lf 15369609349)) (node (lf 1013431976714764496) (lf 9002749775282748817420) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 2089087)) (node (node (lf 130304812884133) (lf 109963242962996) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 936825693675937804) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 8707836058382994440206) (lf 136905372803303) (lf 136905372803303)) (lf 3326247)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 139650191573046) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 1130531059349127182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8707908119275567382548) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 8265006121918684200988) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 1130533262801600592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161841) (lf 1062958370958917680) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429905047) (lf 1008892084880957468) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 1080962874132250676) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967398977738) (lf 8707754990291166740488) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 135805995245751)) (node (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1135030259721961550) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 7969885229540465754124) (lf 7315726437) (lf 7315726437)) (lf 1729451534465237056))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 7583703087) (lf 16644636744) (lf 7583703087) (lf 7583703087)) (node (lf 6510223437) (lf 1130531059885998102) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091621) (lf 8707800033984021921814) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288457229) (lf 3441021) (lf 3288457229) (lf 3288457229)) (node (lf 9076626847213796245654) (lf 9297969755648862617644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1130537662861443182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 7674737348549831868472) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237135) (lf 918833285130903604) (lf 1237135) (lf 1237135)) (node (lf 8523341879) (lf 1135043457754038326) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 6051171644292049518604) (lf 16980353237) (lf 16980353237)) (lf 136905641238745)) (node (node (lf 127555698196616) (lf 98967589650476) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107668906183) (lf 1135043460572610656) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 17046683726) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1130534359494672422) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1044925280483147812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 1117015864433705004) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441764553) (lf 7305577260705321746440) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576213) (lf 8707836089169320017990) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1466531) (lf 136352327295040) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 1117009268706017344) (lf 12953559225) (lf 12953559225)) (node (lf 1827031) (lf 6124994649384040972300) (lf 1827031) (lf 1827031)) (lf 2056435)) (node (node (lf 59926403964941) (lf 109962840309806) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1130533257969762312) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 936826793187737614) (lf 16040911015) (lf 16040911015)) (lf 3391773))) (node (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 16644964464) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 1130522266074546232) (lf 14295916693) (lf 14295916693)) (node (lf 1144046262788341934) (lf 8707908128071660404772) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136348821) (lf 15033172035) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 1117010367009701934) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 891787497708060680) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 9076861052532334362712) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 1135024762163740739) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554284164) (lf 1117024662405906504) (lf 125358554284164) (lf 125358554284164)) (node (lf 827459) (lf 7969741114352389636108) (lf 827459) (lf 827459)) (lf 1148555360443678942)) (node (node (lf 1062944631225090188) (lf 117659824472116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906513101) (lf 1130531059214909452) (lf 15906513101) (lf 15906513101)) (node (lf 16712016103) (lf 675621311187435540) (lf 16712016103) (lf 16712016103)) (lf 3522861)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 116561118134336) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 1130494775867523092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 7305649325995941199894) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3195253) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 1117004868243521564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1130531064315183192) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 972891874627551280) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221195) (lf 1134992876326379548) (lf 221195) (lf 221195)) (node (lf 16980123837) (lf 1117024661063729204) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 8560226073697495678984) (lf 6510321693) (lf 6510321693)) (lf 9372063017957968363734)) (node (node (lf 12416508041) (lf 105563585773596) (lf 12416508041) (lf 12416508041)) (node (lf 57729259986953) (lf 1117024663211212884) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 7969930265536739541004) (lf 7315693605) (lf 7315693605)) (lf 3260675))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1006706695) (lf 1006706695)) (node (lf 7583834161) (lf 116561923440716) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 90163174998043) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091565) (lf 8707908120375079010326) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5436219407) (lf 3383707) (lf 5436219407) (lf 5436219407)) (node (lf 35737953558581) (lf 7896071249239915102252) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 630578717843881992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 8560226100085774745656) (lf 16577880243) (lf 16577880243))) (node (node (lf 1826959) (lf 136351522775092) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 8855337980866691924032) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 7674485122781442850828) (lf 16980353181) (lf 16980353181)) (lf 1121531563521933528)) (node (node (lf 7181017131) (lf 112161729380396) (lf 7181017131) (lf 7181017131)) (node (lf 15638077641) (lf 9372081028500401651824) (lf 15638077641) (lf 15638077641)) (node (lf 7047274535) (lf 738668407435853838) (lf 7047274535) (lf 7047274535)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3178841) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 16644735060) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 101163324604464) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834670) (lf 1107975676205858852) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 1144050656337707052) (lf 499763) (lf 499763)) (node (lf 136903762043081) (lf 6124994647185017716744) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028053) (lf 9076861042636729712710) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773132750418740527108) (lf 1144019866924638272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 9371909865326282195008) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 9076473701182937939980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389566557)) (node (node (lf 59926672416781) (lf 117659421818926) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285802504266) (lf 1130481581190922252) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9076870068535266164902) (lf 8781478919489890746382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845))) (node (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 17047683198) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 1130537659237564472) (lf 16443482325) (lf 16443482325)) (node (lf 7584211053) (lf 7674737338654227218470) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087049461892) (lf 2031779) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 1007699) (lf 1062924286098276360) (lf 1007699) (lf 1007699)) (node (lf 13798700558169410289718) (lf 9076870070726705397868) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10846928735012479320070) (lf 1144037461594194016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848834) (lf 1144026463994495052) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892581) (lf 891789696731316236) (lf 1892581) (lf 1892581)) (lf 9408965512754617893054)) (node (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1130538755796418572) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 828743699055116308) (lf 136904835899593) (lf 136904835899593)) (lf 3506479))))))
set_option maxRecDepth 524288 in
private def p27043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ee83d82c4a0fb22d443a855ea0f7061c7298a3713ca182411a8a76a0f300740108dfd08f6169c83bc3c306ed41d61028182a0e720cc82e8182a0e3087c737506f86a20b12836c12b00623eb2835c35b0b8a122c1c1506989221ad437f506781a6041a7fec14f1ff941963469033a0661fba831c29104c20b0c8125061800e16c423c8376a0bf20bc45887b100d1417643887eca0a720cc82985e2a0b7101404f50598b2e17a282bc5d30e5241562c68678a0a721c444750519f6e221a827c2a91ce541361038182a09702ec824c1371b89411e05d8dc4a08b1c843368592897f0ebc7de44bd897a143425f504380ca3d7a820c457097540fe35b85b10b2540f62d884791f7d40ee020810b000601a281cc031206f04ac7ee503585364092819c81f11221792818c023003e359a817c35b070604248098830a05b1234518502b8b8a12441c150299ffe01144478069204f21c43db42b98bb201641c742b7856e0bd415c4faf829a3eba812c14f2039408e0a78293030a3f142f55021894a0e3a80fc14f03063f34034501d8b7e01340c2501b8d6e1cbc3925019829e034c1488185202f042c80ac7eb2027225c3e8428b80be0e32143c28b05de0a1a808c4a30711403e1df900d8b4e1832805c30b060a0c1c55b50098a1614141a3877aa00f1c2c6ea500581ae03e2801c2f305da1df23f9c89d0fe540068008a51084e2912800c439086228f23fbc82d0fed3ffe2de85e89ffb1f9c4178183015a3f4a7fdc1bb04253fe62da817688ef11dc28b4ff780ea026a144c10f01ba0a2416e4ff5868a0d240cb4ff386860ac27f8cee51dc219f47714fef9f1a0b1a7f6c81f1121058e0a6802503c2058a7f5c0f705093fa603a809e8e4f1adc37947238e4616243934fe79d463a9433e8ea09fcb054c7f1c5db032d3f8619e8f56918f14b42978378903b231c175882d1039202e457880a9fbf07d40fe81c301393f7603a809c88b311643614fdb9166227a7ecc1550386006a7ebc29303093f5600985929fa717241c0c35b07013f461ad8051070522863f28897114103ee01c80fa9f9f054c2eb85929f9b19dc3d84fcb81be127c2314fc98bce3f1e0c18fc58cee221a7e1c3a5072e2f3a7e0c1c1044122de23488b710a322bc4284fbf878a3ef601783769f77164c3ab8fb98d7a145a1bfc35b06fd3ede458882e9f6b05340b14fb380aa01ba35cc7570d713ec633981c106011ae635c85169f5f09742cd802702c90b0e16187e711622032376c6ed0ed13eb606b80fa9f570f4c28d83e0814715641a6877c8143028400480a28e3b1d542aa871d0ef53ea630284430d611ba61a087550e021dea36bc6e90dae164a3b5c755068215443bd85d3063e14c43b58fa78c2604021f4c5511f490f8e1f184f307d13e963aa83410ef93e8e5378a730f0229d27d0ca6f14e61e3c5114f9f8a761daa080c7530ed21dac35b85ab0b2503f607e800b02013e7601c83728f3b00143ce879a9f3718641ed4f5380c63d4a7bcc7550e021dec28686c29ea712d47a94e2b8b4e0dc2711c6870b7217aa6e8c59b02c511fe6e8804108fe01140608e289bab0d1c3bc447f9ba2030406180411c56010c7bc8dd100820304711447588ea11fc28b4dd19ba20304022803f026e37527bfc5b90d0617aa6e8cf7f0182010c01f8dd09f3314d42034f978b9e0e3a7cac3ab071d3e4e01c80fe9f23098473848619162221a3d0c7a110c2133a781cf03153e022c5434f8f81ae04623bfc7550efd3e364468f8b912e20427c4c1510076006a7c3c4570a2d3e162b583f508913e0e1d68f729f0316b420083789ba304dc6e84f7f8182030c01f8f79026e375a7bcc03d0bba3de27beca2b0f0e289244ac8b111293dee60c85169ef30ea41c64f778b6a00ec1ba47e391661f8a1d8c4a507620e2a7bac3b31ee7173c1c64f718f12273a7b7c4a507620e3a01bc03704fe03fa7b6c89710c13dae2ea85dd04453da617882269e2b0cf41ac48479e2a211a7b3c5550ef93d963aa877c9ec7184c3384f618eaa065c2eb85db0efd3d7e2ee838c9ebb054c0cb4f5b86320d627acc145133d3d5e0e082269083210445f88729eab29ec3c68a809ea717641c84f518bba0e427a7c1530bba065a7a6c2db14fd232e45f88408f9b225c3e648a7914e232a7a5c531064a3d263a9876a9e8f21cc42bc8bf10ad3d163e288748f531ea4423485b90ea1fc645a87f08f5f1ebc420841e8f4f1e9c42d4f4394563d060a189b29e7f0c6c7944f3d900a22bc3ec47798eaa1de279dc6130c993ce60e082229e6f17343064f358382191c0b581f49e6716242c686709e6315fc2c0867091733c2c45c4f2f8ba61c8244dc7a911353cb615d82fb04553cae0aa815706013ca60e081f8959708fc11c8aca9e4f0bc41114f17865e3c5a792c0a50f521f0c06547d790461f1645a87d68f571eac3e24f2382ce0c840f94803916a200a790c3ef0a2d3c7e18a852b1e113c7631181e69e37070419083009e33046c29581249e2f090414f482b8b620dda33bc8b10fcd19d633a85870ced1eb63d6882a90031eb44004f15913a23123fec89d0ff91fe645f87f89e27035c00d4f1188ae1212787c16d036522f645f88bc9e1b0c840fa487f8afa221c458887e9e171eac3ee4f098236021c0938f0781963c163eb88b50f813c0e043808915a1) (q (ReplayFast.packedGroup 6 0x3114076907f03060a341038e6f0182359c1f9851709421dd2076d0771bfa034c83c8c450fd222cc3cd87cb000a03b40428fcc8583065c86390b0832f398c0018e6b032e0b0439e90a08583398c3be8e61032e398c73587310e6e3e446748e531cd61cdc73887311ce6000c1c982c1203e3922160c35100a20a4c10d87e7116220341608261217d407e0d18e6a9f2339c47398e6100060e4c735804520f2169c83b8dfd04c23e4472942c385260b0c10d4f9186a20b1c40788111166225c3e587eb0436392405d80c102a637147c88d66832f398c0018e6b032e407c850ce69073a06ac674501f9cd606ac80f5017808a034c80b501f99d2394c8258e6b0342392483b8dfd008a311471080d3203e405e14d8491202e41fa3bac7750e45427e1c9806e8efb000c1c98e69073a1df2086c05105221234862810d0fd541de2d390769f2300d403a83770036119423c80d11f2203ba451c7ef0d9a207c451509580a242a20cbc0030726065c858877da18633a20cbc1971cd642843be507788f641da40ac8bf102a0baa3bec1a319d1065e7298e6b034639ac001839319d2169c62280c1213e359a001c1970006017c6e280590efa33a22e2c5cf0711000e0cb8e6b0b8a06ac0014b3f85362cfa3e8c47b1f7d000e73581970b8a398c67487d11c921724001873d0e661ce47348e731ce2426424586b5106621c445586ff0536425471040039cd6065c0018ce9212b394c83ac05b208d40be0a7907480071f447108e631c921724674803d212a39a4246835b070620bc45887b100d2000c81750959c42398c3e88e4919d200f484a50a38d6e1c7a84acc4520ba394c80fce7301823f368518d668fa306842e2ce630b8a015c72485c91cc20154710829106b600f47e68e69091a0e0c418810d912e1f440864fcd80ae014c02a83cd1c92398471082911b8a28147298205212a275a2e2ce611cc600f40038ce91f9a39a480f8e490b92432c710805b1b8a02d47fe8d6711621ec44068069004237f409585c5200a0d3c12a82c6a197123486550d186c2027280fd0c719d13f3601e8fcd00c2016c7248dc520f2172480f82051ca53f3683c8e61007a38847e690c71c91433e2e08415070143362c68672a1970d6c8654fcd80d23f3486250cb8b9242b486250c780ba4282862c29120fd065e735819719d20eec0cb8ce91cd606ac7318e61218a388472990c721930f1c03750c78052359c05b9048a18b013c1ad81a31c921724148907f0fde207c41a8383091a39a41e690c3805e01ba1ddc5cf07760e32860c6ff212e1fba85fcdfd217b00ac0374b1580a22c5285dc31b03e542e66fe8e611ce20a1c13089eea09f121c245904f023142b67b38382a15341fc10d828d215a39ca852c5810ce542567f9834305f60882842c2f1044141c6014806e8f9f22c43e74197832e39aa7ebc2910309204e01a88129f5b15dc2ba8571092240ac14a8b3f9066425437f4b15a0d63d9c10d45c5806204ac7d6814b0a5a04ec2b7421b829e3f5a0cbce53017637142e2860b0bee065c39981a11ce6392402190a920e1065e2e285f70c16181c72980c11ace02ec6e280671cc206b459f908500ce06b40a985f70c16181c398872b1cd239c410d819721721c441c78e628437398403a8e530436087c1ac8e6f02620c6418d8689162a026c13090a4a173054c0cb8711055e40b471050859ce64214838c38d1cc52cfe1a88b3f046e1a248388aeca16f04ac04e50b381a6042a810c5cf076e4082850cdc50efb02ec72945c5a16601143be8e732142392482e8e210b8a0074010903120f237f4734812b20d6122c7d6882f08ca22c442f84ce8b8b42842e28e48a0bb0d6c14d902b20fe3d9e82e88328b8b1df4739804500d217143dc87b1103e22c441a8ffd1ece3712854cf67106621c43f6907f053642aa850c77d1ce642160a98045188a394c05d80c11b8a359c03a8f67105e22c43d8907b003a00846fe90370036100c1f980db214141ee02280689ecf0d6c81590aa8efb3d9c72980c11ace1df473185a3006a0eb4409c40506e91df67b387b70efa42a23dbc0c11ace00846fe8405206d1df684280bb1b8a01140348153008a0d6c2e68c450f72207c41a87b7032e086c10f8e6f0b820e0c2438723027e1df23dbc7b710e2204c146907aa16b100c1f98516895312a428b4f679ece42ce7c18e62a163019c0d650af8aae145a856c4a702313d9e7b38e532153392405d80c11b8a359c8548e690b920d6c021814f212207fc0c187ef103e20d41c1848d215704dc71050a98182359c62290a2a14f07fc05950a5806237f2851c5a7078600d41ba837708060fcc23885170942158c2775037806202ec81b8dc49ecf394c05d80c11b8a3d9c6b3509f80ea054c01a837506ee006c20183f308b642827b3c1530b9a3d9c356821f213e065a850c13f0a2d3d9e72981a11cc239b42e68c451ece1adc738869306a21d745b28bbb063e1d9a7b3c153188a427c0cb87210e4a0d2c10f8f66a13f01d40c380b2a13b0fc428b509b8e02164a84cc04520d5425e40f88ac910322cc440857ca12b21c44555093913e1b2a848c07501653f5e2e38fd6a11f184c327508d8c2619ca845c69f0b9619ca844c487210f0a3408c508583423982841c1c9060142060a785c70536061283bc03920ed41fe0a785c90309) (ReplayFast.packedGroup 6 0x394c51b88fd000616f406d85e900d6221c4588ffd0fce37140c181ff045e08cc05989cb144e01ec03a90ba9023036c408819f1cc120467298dfd1c42036c02b889f0fa2000c2de835b188a17a4443888d1162225c4178811070640ac7398f9114ee2cfc24388ff1fc61c8c33580a29bfb036c44f87d10006035c72980570b7a0d6c2f48887111a22c444b882f10220e0c2438119167f0a340c382c50466279244fc89f1c9237f47308b3f1fde38826fec7d101b6000c2de85e9110e22c43f38e6b1c42015406b9094913f036c02b83c521791f4606d85950fa112ce0018e6320320e6c44f8e49096616f41ad8dfd1c42123485fd0bf07053f1e0a78e23040e3f1a85fc83310e2394c44787ed029e17ac11b81829bfb394c06d805500060e6c0a785bd06b6405c44388b10fce20bc0c1838303fe08148278dfd1b891f4e35a849105361f4a80cc00301b639a47319019207a39c42cc8393113e39240a785bd1ca642fc6e2820503061fbc40f88911f22179285fc0db217300bc84bc05300dd412600480b29f93053c10386871f913f167e285e6a03312cc734889f1c9240647314b3f800616f41ad87350e7639cc73886b509222cfc815501981b63fbc710905d1ce61cd41e28a369fdf394c0a780030b7a3fbc73885991ffe221c45887e7030608148244fefa07a036a6fec0150165227e25986b3833e036a259ce631fde39a47308dfd000616f43598e49096638842469018896739a406d80030b7a0e6c73086b31c9200bc58a8e73188a227c458885f110e17a47e685eb20b21654738867b1cda3e5424384b3095a133c232909c9f2b1adc00185bd1f2a04dc6e28ce91cde174c309903f0ce21c2c47f4f9581b6015400185bd023204dc00c8dc519d239bc2e986130b25227e00185bd026e3ff46e246b380060e6c2de835b0d661ede710848d070620cc438888f212d1ace85f8e730bb6054c001839b0b7a0d6c07682af1ca63e544448887116622c444f882f0706121c7c886b30f6e39ba359c0031cc237f48638e71050e1664130846713f627d436686650d66164c1b390b8a18f1adc81f866d0e5142fe001839b20d620cc438888f000616f484bc0030bd61a5c72947d382161bfc84b87d29fdf37f473080db207a39c413080031cc2036c731903d1ce216642de8e530d2e0d447f785e4a1630df44f950a9a07a39c2808c5d92021412e252904aa143129481b484f916a213a84ec3791f0242723ebc7d706a541d61ad907489031ae428b80df81be118a23bc48108ed41f600185e920b216647368e71207e184c83ccf7f1cdd41ce2cc85e8a0df1a0c2f3502d8bba0e3a7ebc14f030939ae0a785bf1fad036e06d8e5299d3053c867820b20e51ede867904881db01840a982af1fc5036e67480ed0f6e000c2f081b11cd6000c1d38041205a3e3c06d502d80060e9c3dc881f11223e542b88f910bd93e560018f910bd51ede3db80030bc21f2c0d84f8f804201a23dbc00319d203b426185e11cc60f3c83781b1008a000c2de83a71f1e37f401080690f6e1ee4835881f1ce622447ca4f8f80060e9c8168e2100c20a947c75075891a0e0a837c0030bc206da076c0ed1cd141360a7904ca097018c1c7504788f213c281bc063071540c62df902ea04301e428b501f80be0e4280bc6970bd53fb683e884e9f9b16647ff4f958bb60a9c7c8901b0bce16647384f918d2e000a076cce9000617840d881b701da1cd439d8e731ce21a5c2dd85990bca221c458882f1f22398c03285dd1f2a137c1c64f9180060d6c1cf8045205639ae8258e2081db03b4710904b19d1036e06d8dfc9acf0d8427547cb80ca3d4206dc03902a6311405d80c11b8a359c02e8075206e006c20183f301b642ba086c75d177503b607683ab01da0e4c6748041000617840db81b11cc60d6c2de87b720560e0c73984870bb60a9c392901b0e46160c35e8e710b3239ac00185bd06b61edc1c18487188a11ec01c84eb06f21544463851707e60fc48188e6d00d21a443dc8fed0bcd03b667480030bc206dc0d880ed051a0434020800306b616f41cf87b720560e0c73984870bb6406c73885990f9639ae6fe802120511f2e23d84ec8f6f000c1cf85bd106620bc43888b1111e1ec403487b71cda1e6e2cb86910bcd03b6076810da086398a076c003073e28141678187143208cc4eb40039cd603b42e78003072604341608ce8895312bc254477d80c64082086c10d1ca51dd603184b5071d0436076810d00be411a161c04d20310b0602c838c832f0e4c1c6410d81da000c1c98f731cd503b673582c119d203b40d58e6081db0b0467480ed021a39a2076c197058233a402b8e4900aa38841488e630b9203b401e8e6b0e621cdc7398e7109221ad437f88a9112e1fac86242c181da065c01e80071cc6000c1c98e6b073a39a439e87310e6e169c83b83771cc239cc7388dfd050e136413082c113ee392424880611c4103b673580ed19d206ac161410d832e015c72480551c42043473142c39ca639840cb80ed19d200f473180551c42015c72490c50fce22c4406829120dd0b0613082c281db398c001839d1cd2065c73590771bfa0b040d08e531c9203b473990170ee903b60cb803d0006398c1ce8e691cd60e4c2d382c11ca60684724800706ee11c423283750a6a03b43bad0751c4103b62e4814f06b6))) (q (q (ReplayFast.packedGroup 6 0x3f262ac81409f8f15442b74fad87b20202796c3431e593eae05f80b91ac53e7e0018dbf1b921a6440686b116ed398e7328dc31c8e394473185bf1f2219dc44385e70b2e20347334f958b7a0e027c8c04920613e362df8182871f17541c74f6f9b920e5c6e14f679ca20e5c72b4e799b8e0e846e4468b8d321a2c73c4f61914a3d9c7104f5f8b4618327a7c7490d6e1d1a78ec5c9040a3c5e73488a49e1316b41ba4e738b7a1a642f588871f6e0e041bf804b1b8e122c6e74e719cc21724737c2051cd139b6208840f1b9539a641a87b70305398e72886991cc90a2606b82889ba3174c8224ce98ba6431a45fc5bf204522d61cf902891670c4c7844031806222ca458c5bf1f9122be2df8fc6915316fc80b489d8b8233a244bc0512195224e0a98f60910b0c5478e47e780c21f9a441c39b1f9921f6021902e90f7014482e487186b640aa437c05121891dae0a68dd08ddb1d4c37643e98ed60fa2436c4231f5521ae0a38f58824b046c09247638e961d8a0b0c14d02c1057e0a6815e82cb05340b241278236049a094c11b0251048e08d8122905b0afc78b417f829e05fa1c1c35b0705060e0a781828303053c0c047738e9a1dca1c2c35b07091f7e41687de8f8f20b43e3481790fa205a424c87d10f520f643e8848903f21f441e47a5903e1e923dcc81f0f711e8e43887a290c721c4431483390e220ca3cfc89d0f3d20ee44e883a8f8722743e14805915e20123e4c8b50f911eee45a87ba907322d441c4819917e206206ac8bf01a901ce45f8072900f22fc4034869912e22a23ccc8b10f31184644986108afb22142be4867910615f2281c86f0a05206e43585029033219c281481790da140a3e4c8690a050bae40d82ea8f7b206417547bb902e0baa06ac7c901a901ce3dd80728f3f1ef403940058f3e00123ccc79900091e8e3d180048f4b1e940024e618b92014420883809ca717541c44e498096433a710c05120fd37f61ce90989b8b054c7fa4b3f82a23fe222cc75708b1058e2cf8162914b01447e948918aa2400a409c7531f3d0ec603183b08fdf018c7b746c38eae1b0a0e5c15503951dde3aa87768ef71d543bd417782a205da30ec7590c391da63a987688ecf1d4c3b347658ea61d92129c15704a51db63a9876c8eeb17643ba471d868e1c72051c75501451f460328f4e8d67012c0288dbc89670fe41ba40db85f60bdc159400381b6398c259804b1b8a04dc00141fd88ae12da06dc0db00062cfc0cbc0552185000e06d800300ae38840cb804f1cc617741c68e21032e013c59f8e62832f1acc06d800300ae12cc40985dd032d07de0fb82f103f91ace35980039c42392402684b301b60ebc0014575809a053c85990152039000e06d804d09660164001829b1ce617641c64003809a12cc3e88e691bfa036c02c80030b7e409472987ef103e2244456838d000617642ea8e731cde1a1c37f85750bc91f4606d804d0966000c2df88111ce60a6c72990250fde207c44880db0fa2000c2f28687114a39ba6fecdfd01b5311602c806e9027204c7348e210966036c0018e61188a39240a785bf052240743f7881f10ca22442f48595075e12fc23284cf1bfb121c24782b91ce50b161a88697058a3e342f64c458966177406d8059071a12cc59fc3af01b522ce09580f9002a026a409c0db0966000c3e888111ce616ec4528e6f102639247e48e52914b0ee4430c059105f17541c64813877201647af48118772128c15c41858b7a06144308ffe901b16b440947dd8fba0bac43e881a8fcf035c40847d181b6000c2cc90a88f6f207c3f744b38006398c3e88e69073612cc2de835b114a1edc47f87e71c4212341c18a69106612f4438888f10191f9e3f380030736036c2de835b00aa035c82790be8fcf23fc001839b0b7a398458a8e73101a221c45887e71ffa39ac8558dc4901b000c1cd85bd20fa174c83c47b78006398c3e88e69073616f41ad87b7101a000c73187d11cd20e6c06d84b3005616f41ad805501ae413c1c1882f1162217c267846505b203fa406c8a50006398c3e88e69073616f41ad8e61101a388424690ad1cd520367308e630fa239a4001839b114a2c5473980db096616f402a80d7030a22c4406885f110e3ffc7e690590bd616547388e6d0cf6120c7c982551f2a0b1c243879309a106160a7835b0fce20bc0c29089070522963e880031cc639a41cd88b31c92054c2de835b114a3884246838314d220cc25e88710bb6223c83e48a58fa2398c7348e490966394c06b88a5106621c44478003073616f480b48b381b639240cf8e630fa239a42598e611166388472980030b7a0d6c1cd848d070620cc438888f02a6388c7ff8e6f1f5a175c83e8e72916739a473180d7114a20cc438888f1ca6000c1cd85bd1ffe3f3482c8e230b2a39c47368e6f0906184c7c986d51f9d229606d805700060e6c2de835b070641ac2438e7310230abc08c47d181b612cc731847b1f7e16b43e88e6d0006178472986910d6229da3e8c0db10220e4c001847b1f7e16b46228e211cda40f473887d10b7a2cfc7248dfd1cc21cd4739875d09220a6c35a87d30dfe03444528f93116609548494dfd800616f4408839308f6036c7df85ad167e39246228e211cda1f448328e6a988b00ac7d94b3f81b600ac47ec05700dd227e1ec840690231f4444f88111c92) (ReplayFast.packedGroup 6 0x3b7c0288dc91bea40bc3f487e303463bf4725c001207a41dc7808e190352098473d802702c937260d18efd00021df476f83cd1b663a1c440c05100aa3ad40378009003a00b40148e7b1b62076c7da88810fc1371e02682911fad068e75a8db31d0e00042df8dc91dbe01641dc81a31b9e179444386771b8e013472084a51fc5373e00085991b9b40f47804dc78b7e060c1038dc69b9336cc74385bf1d6a0004028903d078a3c042cc8dc90cee221c6e0c6970bc936ce00083c51bf11f9e28284ba853f15fc1c6420386423ca2023c7e31112179a000c02f1dee011c14f8edf1b66000477e80552191000673d80551d6a17842de839b0b3600bc1018ec70bd206bc444888702a61f8c7db8faf1c32035c03783c100363bc4000825504be03fc2418f00800305840b281db000236c41c08075082237d2101c59b073616f402a8eb500de067c743805107823bc434c82030fce179a6d9c29f1dbe011c77b81a91dfa36cc0cd8e869b6700b41cd805500de01442de80551d6a0f047788699040615c43f3cdf5110e3edc6d9848707050a7e0178dc1008d068e3438dc6808f011c76f80591b9a36c4014829e808f39043f38df5008e37346d88ef7091a373c7258e8703463bf40cd85bd073639ec1c1859b1ce1392e246804700523ad410285c91c963bf47378e6b1cd33bc42d384b29c9717241cd8e690705373e6e78df5017e3ad23f3cdcd1b62390477b8e4b1cf639b41c987e71d0e068c77e859b075e3b7c027848d0b7a0e0c738d0511ffd1f9e1c987e7075e3b7a3f3c04d00ea014c24685c9070620d43db87e69cdb37346d8805320e139ae24683950705392e03a8053034a066c0d48ec71d0e3bf40268e6b05221fac8098f8901a2041a6e6cdcd1bea392c85c4e65805a01ba726c02d03ed392e75a80c51b9f0f047784dcd816e3ad21ddc05907751e863d088309b93430c73580551c81371e4178efe9b873b7c02c8f729b83015414f47e58f9a1f9214fc3af00dd096e3d987b10fc619dc0b28fb503063f5c186825b03760cd43dd8809053d36d60218f8e9b6719dc6048e21002a421a038c5c900a2053c1ad86771f6e3024710838300e204143cc4ce98b920144103840f1e2d30262e48051110319dc3f3d0a703050e3e10f821d8bae3d72100c4610d7e038a09cc20100ae220409c8f511b8504e6440820100ae0e3c1c980030346067c0368dc91b7e16f434c80c50ae234dc443888d1f6e3db47258dc70ebe36d410e8e6d1ce60abc07681190272005452882270d56070482d475f809e41d210ecdc7018a34dc1c9821d1b9e39cc245875e843b370460481530fce0abc0768db3023233a410e8217002a03746e682870602119c130813121a227d2725c3c5071d391e3688592910308040d188809c3f185c03b4e1b86760d626e5c7f30f792206440804b000610441c78393017e387c72b4dbd8d321a1472d48819c3622047284c078392164a602c48f0dfd19861048660915f120c1bc48a58c3601de03b81ca910302fc00148178aa615ba3cac52f0add1d861a383008ebf10bc26846b39eda20c22f5d06b091617aa308c5310ec917ae4188f6d09a110362ea8390881301347354201871e0f1c1c78393000608046e48e4b1cae3994101c0491ce108061c78003035e0e4c1d785eb1b7a36fc6e1814f0b7e1a643598571115e2224443888b0cee3edc4538e21030622940ff8201040610242068611078a371a308c28d0706372c1ad8c05180e41ac2448dcf0ba6415c80d876f1b9a16642ae87950eba1d843af881705d6184412288808bd717ac7218e470d32104402585bd202d17ae2f58e4d1ca117ae7c886990cee17aa732c3af1cc9398614a848f141939161c98e449c3f16f470f83809c9b398470fcfb7110e391270dc3af071f000c70d838f00ae36fc83880c51a6d0e3e1c78e1b00ae40b40018e4d1cf1386e1c781971c3e386c6df8dbd1b6a06ac6e0829106a2281450c833b06b20bbc1584e1b9c3e0e3c0cb800303563d9c2088e1b1e3a02fc7214f1d80963c747fe8e4e9ecf3f4c73cc0bf1ca1387e70f81971b6a36f41c78dbf00063f8c6e1887b1b9e06bc0628d37146212346e387351f3d398e23d83769c3f3f8c1c781970006387c2088e631f55387e70f8047035e02fc72b8e511c8616f444e8f611cc221ec72d828d1f6e397c44385d3203639742cc86950bcd387e70f8411202939362088a2c9c8b1a542b8459d9caa123c72f438f800616741c78dbd00ae40b40d18f6e871f065c2ce8db5000639e41c78fd320ee36cc81e8dcd1b8617240d58dc1050e098485882c2871f3dbc6e4805905720e3c2df903d1b9e372c6e6829b0d0a166481990248b3b16746fcc05721851b3e017869b8b4e0dd22cecf671fc639e40cb800303563fd434d80b9017e358c7278e5110de1fa481e85a720ee20347ed8e5d1f7e37ec72c846504c216743ae86ce8d3706ac7228e430d3640f483b8e4d050e37e413089fb0c0e27f27fac0bf1c393d9e7f18003017e3d9a73cc0031fea39e46e38fd3072a370a7fac003188a02fc7fa4c45805e311270dc04b2006386a80bc38120a215c280ace1b0092387c801cf1d1c393ff61488f609ff309240714ff59caa0e547284fef8a1a15ba2f6c5cd0e56428a2f5c8870ae317b42b885ea9057120c4154fe380b20e2a7e9c0591f2d)) (q (ReplayFast.packedGroup 6 0x9fc0d187d1020e0004699825d00d21ed47c582c706a23ad213fc03f1bea1f3c4178edf006e0004699839d07323bdc77886a30765068e01f8df50f9e20bc76f8037000234cc75a827f034603046d8427f806e39ec0d38ec7007e37d43e7882f1dbe067474387d1020e16e43d8867704fd1f4601f8df50f9e20bc76f8037000234cc00e80230042007c7378e7b1c3236c47638151033a41dc03a81a31d0e3bdc44b8e4100b63c4a3e7c037077e3eba2b9c1071bea00fc0ff821f1d0e11f62e4818284ff21bc6e74107807e00dc6fa80011a66011476f83ad105d00de6fa803f000234cc01b803d0082010c0228e411d0e3b7c2eb821f0fa2045c1c84037806e3b7c01f8df5105e0ea47d74037800234cc083801d0042007c70c8db104fe3bf42de80011a660e7c083801f1b6200dc0ff8df500ea15cc73d888f1ede02cc778805b2032390213fc0011a663bf41cf85bd0ae639ec2da8efd20e609fa01bcdf5000234cc083801f1b6201d40108e19003a3bf41cf85bd0ae639ec0a8803f006e0e0c418883520261edc3dc8f8d1d0e01741c7801b051a035c81d8e40806f37d40008d33020e007c6d880750ae639ec2da80211c3200740a880370036035c720848d1dee11ec1bb83bd1f0500de0008d33020e008470c8efd073e16f42b98e7b1bea004402e805b1d0e39047c6848d0cee3bdc443847b006e41cc7804107800234cc77e839f0b72409c4478107051a3ad401f8df5071e3a1c77e80011a660e7c454438f80ba0e3a083c5731cf600046998efd073e16e43d88fb70b7a40a43af8ef7204e223c3e790731e02419c0838e1901a211f401b50299b9e37d2812c1371be916e600080691a6515ce6fa800102b215cc02e81b08ae73bf42b98edf204a36c40008d33073e008c23f859b0b71409600081591bea409401f457382b237d401f800100be15cc6d8902580ea06c4811c21f016515ce00085731a6511fe23f80688ffb084c3fe87bca03b0d342ac877aa03715443bd482f80be20ba80cc0011a66409c41980690ebe007c77b8db1202f16d41de84b2a02b29dc53e878114fd09fe780827f090605dc1bc809901f9403e2c490cc880700d42018374a00709740af41098b6a04227fec6a3201d3f4e18086bb8d76094a7cfca51084629ba7b3c85909253d4601a83729cc70eac7314df5800234cc6fa80bb1d693bfe25883909c9716d401d83788fdf01e47cd476b8c36072a330c67b0ae116e6813888f000234cc1cf8ffe807f0004699803f1b6215ce0608eb4821300ec1bb403f9ece3bf40008d33007e0e4c1d2839f074e3bc476f8ef7006a0fe47d58f7706e616542bf85b11cf6119423d87ef1e02008c70c8e4104c6034c3b58164807f0004699803f1ece3bf40848e7b0b363f4c77f85b9000234cc0349027111e41ba01fc041007e390409b8df482133f4c0008d33021237d401f8069021237d47258edf1dfe3d9c77e85b90f62409c44a888f1d6a1a1c2f385730b2a19847d584131de1042601981511fa6392c76f8f671dfa0004699807500be006c0688f5100d21ec433b87cf1f3e121c08881091c813d460008d330082010c7208e8702223d427cfc05f01660e440ff85dd1f3d3c861fe8f209feb082c7c64fd39c963b7c0008d33004639ec2da8fab1f5f3bc47b7c0011ede34ca7d5c3a90965392e01a8e4a9f3f3e347434e4b800234cc0228eff1c9637d4724883510661ee444780691bea00046998f9f017a3bc27cfcf671dfa00046998023004239ec70c85b507f212cc1bc83bd09063bdc4418f009c9701d40008d331c96008470c90b707f23e0e7788f6f818e3ad2725c075000234cc0228eff1ece3bf42dc8f831de20fe47b790b71dee38647c78e4b0f613e0e0008d33008a3bfc7b38efd0b72103c82f83809edf0ef42b683f9089136ce2dc8685081e36ca7b3c0011a663ad406380c11de236c478ec5a7077e12ca415c039105512ce01a84b29e2f115473cc3e51ce720ec40d41cd8b4e0732738c5c3209939be0008d330046069c73d4e6d80ca3e0a735c0631ee50ec62e783b09cd31ce47804e4b9f6e1d7c6e7c1371c8137361eb861c9103091c15a47e580b630223b5c7e501dd068e01a81a2876715b422743b187660a2a0e6c3ad06e9068e0008d3307260e6473440718ab6052a000c00100e2068c76f8059077241c20d1c1a31d8e07342de83b0839b068c76381cd076306ac77e41cd80e200a400081a31d8e3ad46e783b1001e015c0298e871bea3e443f486770fc6221c4408ef10796069473d83f906e6027c23d81cd1c32009c3b543b180e200a403783c5000101c60d18ec700023ad46d883b11c8206940d5819f1cf63bf474381db004a16fc026876b0fc219dc8178df500a637341c983b900e23b7a6e6c1a31d8e067c7438eb50762390402681ab1dfa16fc0d28e7b1b6200940ed876b0fc219dc8178df500a6060c0ff8dc9a09201ba440c699072e179a1d8cdb103463b1c75a81a50356067c73d8efd1d0e166c2df8e4b0fc219dc7c88df50762031477843b180020f2c44083b11dbd370e2b684ee9b67414c1c041a3800236cc74381a31dfa0f346e485c91b8537266e68dc89c9700940ed8fb49b9b00047258e7b0b423732725c1a303523bf26e4c1a31dfa36cc7438dc91c82371c3f487e31c9537260d18efd1d6a36cc74380010efa) (ReplayFast.packedGroup 6 0x28c89086670cd61a7c1908755069a40747958fd51f9203b40b381b100d60aa4317903f0fa20a2438981189fab0d3480e86670cd61a7c31d8fd5071e059c0d8806b016601ec03a8f22a247092c18051218cce0c843aa834d203a3cac38087d0a23f160c2bf8724a2330b6488c80a2a23b0c0479581c50b25442e190910a9fab0c843aa82470e2a0c040e181c51faa02ca88dc0611125446618591190ca60c8415e875515fa2e541198331015a0d4c41087f9042606e41a6910aa2330c841a5866b03823ce40cc81f4a22f00d41bc5115802a0462889c6bd0b2544460298fc8a21f01ec0e5510da03a4264051510b83ea09b61368300a2131e3c5d951078ab21dda882c0f70269440e3378592a2031c542c950ff811643f62138896a1db18a487650fb8cd61aa287cc0ad042543de0e3803ea1eb14ac77e48b98a5622e477e50f38b2643bc0c982b2a1e305bc2c9426f84de07ea877c7050e1e164a876c08b03cd43ae2108067019d43a640f87f4a1cf084c3fc882082e70c840b990cf838207d2849c6650cd2164a793c33d1e4d41ee2df9092a0930c4c824502f873a41ea6d9c3971b6507a62d881e8a00716648324faf88463eba6dac3a71b693fd60139002823f010c7fa411d809240ba06ac11d01a901ce08f8072a19b0c4c827502d864a433a77fc317219911f6028847c9cc7175477f48718072398a40dc04f10e109ce2d7881a81b309cc06c48af8b6222ba6fac31f1be93b1e29f8ec68d9f0f1c367406580ca40b259fc03b167d43961a5866f03163ce2827c529209d1f5e29487d7209d03d607a81349fe7061c7f950e38e0a1c3c82650e18aa20d1c3bd50df8a5e11142b750dd860e08e41a941e986e214f40f450db8a4a3bf2865c5292195436686b85930eae092c78d50d7831619a479c50d58cd6028a869c23d11653c9e7938358807f0d0c01f50d187a6148428150cf8dc21d9a866c52b024d36e62458db89fcb01747f246498c92204a865c089024d431e1a5866b0ef1426e383909aa18b0d342ac80a30ef6199c84d50bf82ce06da7e4c34d1f910a3e197822d03760d4c175828f0419206e01981f102ed197e1f884010a2d0b96307865e85c70b94171881a9e13152422a8f09092942de011859b1169036606c86ba9f1b010c7c648af807222ba859c00707193f167e28182a1630fdc32550ad8e26164a44ec051113942ae320809ca0cf0efc83350a98752419a853c3a921470fdc7bb50998ba619ca83cc5b120f14256014809ca127165c2f3508f86a6422e3f98826a0bb1cec3b443c18b5a00bc1e0905ca1130ebc41750878c26422a83fc6d10d8541f63688768a0f30ef483c4ef78b5a3bda83cc47906e122c602888b0a00b00e48024ef787ee3bda23fc01f08fd41d60228382a0df184c7e750678b5a4172832c5bb0bd1417e2d683bd20bb0fdc1ba505b8dbe1da27fec5cb1ff9414602090b28ddb14dc19286ec8f43122c3d0906aa09f0234093504d8c5a18e42c950498846146c046812703b23eba822c32b0a7e3b1c7a486d11f1540ee302870d070e19a4412c18b0bbd202e4058824a0631d6430c8516a05705540a98220a053044408a801aa04b151c3a6811b0a3e1f22811c4bd0982115c2785019838e089a7d7c51b112d3e2e31b862b0b253e0e36c86eb0b253dbe2a1854716bd3c4e2c4857f0de53c2620c87a910b93c0628f8efc83d316c44158377012b025409a41e583d20b840f24efd8626021c0934ef78d42423a778c5390dbe3b1a76fc1870449185630a83da9d8f0cac3b447ef8fde145a659c53f196539ee183822d1cf53ad62d981769d0f0d2c384c709045315543bd422584520bdc1124e7b8376079a737c187056d39a63358e249c831544712c34b1ec9386632e82129beb14c47a44dcf8d9209a26d8c45f01c534ce18f8f4899df15547d2425b8426096c20e4ce18d7a118a0e7c1cf04c9337e385877a996b1fe41094231837608c40f34cb386563d225b9c607036d225e1e983e490ab1b843b4419183223fca40ec7a310cd1f4631d862f0b251ec619487b08f9f143c20347bd8b5a0dda3d9c3290a621da23d8c5310ae504062e981008f3f1f7c42a479d88ae12e22dcc78316e515ce31f8f4887671d3437e824107650f562ec8388876720743b942c18482205214cc1d907c10a5e075812884ff0764094425b9002212a0ecc83b0fb5068e2ec82c0829b20ec1f2410780723c2201fc187044100de01b803f00a2013c66f403f806e33bc0268ce0806f010402180451c49000601f8df5006e1f3c4178edf0002172474381a10765000612d827f03461f4401f8df50f9e20bc76f8107006e02940008d33196632d48128e411d6a03041d981a11d0e01a40a6835b0f661ec43f186771f6e3ed47108381070607640e78299052e04143de879d07aa1e7a1d9cdf5000234cc0d18eb5018236c403a8159007e06b402e902284b7096c70c81a30f9e16844158f0084b7068c3e8803f1bea1f3c4178edf020e00dc0008d33196632d413f83b31d8e068474385c90ae616e412d80688b7316e41d98ec703461f3c01f80370b9616542d08e690c1915ce2dc803f1bea1f3c4178edf006e0ecc76381a11d0e172413f87d1020e172c0008d3300d21ec433b8fb70ae61d7c3398ef70b021cf430645b9807e00dc75a80011a661a8c0638ef08767)))) (q (q (ReplayFast.packedGroup 6 0xc9442a4ab391422d823b5c5351f0d01ee03d876a914b2bc45db407f95661d4c1928feb114a01fa57ecf2b172d01fe5598feb1a720c943a9807f15fa091c1a28b3306012d8e8b28ccf016a02f46c04b338a7e0c946598ec71c3e455257ecafd1faa454c5998b6315663fac29f832500fe0af46598ec70c3e09ec09a808321162d827ead15323012e5e29f8cb30202184c0514afd80fe0b6457e4b6385aa01fa56cc53b102618c40804ab380fe0b2c7f58143220a43e403f8d3915662b645b18307057a3f541a98b97104143e603f8feb0286454c8828d3915660af44f0918103760c548b18fd506a620843fc80a30ca643e45ca5163a2623faa888d11100dd025629e83230129454e16c807ea263050c5114af195e22ee2882ca731fd6050c51190f18f0a29d27f5c07f05aa052a7adc45f0a2d337e305806e969f0d148a94ac18dce3faa03fcf5b06462b043aa807f114b14fc659834d01463cac309810080ff29cc878807f169d0a261a38cde80ff463c8788ac10eaa1dbc69c8ab31eb60c8c12a8559069a028c80e86630cce460c03f805d14e60a248b1853d226217f40b781b322220254037407f8146199c33183230eaa0d34795901d0ab2091c38e8715060222940e59105002a01fc23185930a2e04bc14085b30509458e4f081bb0662194c8cb91630425465e18387fb0fe243b45214ac19eb62b048cacec70dc229c209dc13b0901464e3c28a72a1e3463c5114ac194ea2b045394bb5867202b432e854d084e0f4c12d4af18f0a2d82560d18f0f0a288a559cab315822bc207bc0f71fd60a1c12590f097272ed470c8b92a32306bc0db80571eb9463e0a18f5a9bb337640f08dbea31b181422186a6958308cc1178ac0a31744d40f3518989b23c427fbc0351fed129e39484a7230f155c0a04f5b9eb6052a70cc339015a38628c2c557022e05027adc33f1eb5460e69c89c696670cd419c8b32a30334e456b51678c0e1ac257fc7df22cd2bee57d8afea29b198c8a6517d8fb61fcc0f24d399a7245f47638d3922fa14fc3a98321230618cc8c0834d1e5604028c0cd39230a1b848c08bb3177146168bb8d390dc22d828c1cd39196645f23bfc5cb0efd460669c913322f945fe21380ad019545f68bb814aa2f7176c3a051799d8e052a080d01d0202028a8bbc32122eb0b548b9515584f604d20b8c32102e245528b9c33f06b145c62ab8115028145be19086eb0c8a1d9a8b6c63f0d51457e18b90ca9e330c5c78c4d39a2be0cfc69c516b88ba1c0c36a8b48a2d30b541ac5109848e0ac269cd1091a72288a888c055222134e616a8d38a2cf22ec3b150ab9a061d7467f4dd7a15607ca69cd10914460c841ac4ccf999e34e40618dd6a2cb333c65f80b919f11dfe2e6877e81030c0428a8080a2c702b4527516188c6145a57dcafb0f022c028afd1091445457602a8118a2b719641c245e9872617a210ec057043945660158286a2130d3c88451578e164072884d1091f4105ce31d8172a2ab024c0f95109a21229ca8a9c711022e0ad2884c78502ce052c1908255051229c416c8607041a06dc02b806f012600ac79182fb0501441629c9104914344245db46cd91421b3202ec559069a01728a8c3252249453e31f902c97671e245d9514d8c5a37328a5c6f72293194c3b951478dc23b1a5cbc7f90146194c5cb513f8dca44fa8a2c64103ed422e86e908b1cf544ce31f8cb280bb01748999106a287022478351258c7a204a75fc30921952e5e57f8ad9172e06ec87c4a978c0e1aa240ec157152d1f3e28287ce8cb71d640e28300881708541488352848b0e7c75f424388560df420c420d8c0e059c0d7417b84923c6a064c0b122490256079809480e702b419a81bb045e0c543a5811b0a56021c45990f50faa1f6c3fc88150f861fcc10682130486091406481e703c6170c0bd865b0816189c01180731039450604390f5227339ec89ac7f30fb50a260a58a7513f20a245a79135227229c41a68559014644cc302875506463cac86286e50e9205bc8a0483d907a20a28a0c3c5036544fe0b78286a27b04640a050c58146198c86247ef826602643f75139a27229c289dc0f101e6006a89cc347048e181459190070e161fd43318fcf056544de41d90fc9fd70c8c7f55135969e435453a50ff8a4e18a487f48938c2607d202ec0ed112601747e450a58afe4292899c38f112601840a0512f85f60bc46035125815e006a65ac3f7079d2d3e3c78a6e9693092c3614b2384961b547bc4a978492006a3fac6e50e810a264fc8a751f420a2489290d501462bc45608653169e02b433386630fea2d241b18ac115e208bc0dd894d0eaa15641a6901d2262440454b8b2321ea0cd440fccb50fa91fd611781bb062a149c314808b21da1fd440f90fd169d449653a89f91f420a2489290d5225e028c31c862d0eaa199c2ac834d203a052c898c3230a7a3cac2c9824b0d7a0c048938516a25f028c30985ad0ca144b633586aea2031c6c880512b831202c41125129800e00bc1c883cea24f0f5c1ec81ca9acf359c1e74c079e56301c180512594ea27e47d08289224a0c2c15e82cb1faa2acc1a988230fe20b6430486b108862bf456b8b87037643b2559c23304722aca7eac3311fa9449653a90d51f410a261448a22a233059c0d8428985124462890c6050d5d3f561978ae68513) (q (ReplayFast.packedGroup 6 0x94a06dc2d3030e036c01f41778b5e05da06ec0dd06012e5e16c913e95fb0d343aa832b15f901ce039814321ee01cc0a18a6f0eaa0d347958b971f410ab627d825881bb0ab406e50f786563e82405c32f1015188e004862295b3444c28b45398c8a1b743b342978eaa3cac56c40dd81ba096635f82528253153405690f681eb0c3c292829681d3046c07482590251024e29c8327012603d270fc3371c3d41062ab9040a0b70c7c6e744a78482129a827c31f1b9520b6081882c94df29bc53a424d849a416a537d04f0f1229ba882c7032209442622e8516a20b1c348264fbb8bb23eea881c717098143e60168fb28f7706ec18687baa1ef197469c50f386221d8a875c57f0b5e464283ec58920a9416e1698ff29b9f0cec6e7504fa26201ca7c3c1691f0d40ae194907ca0330ca41804fd59e0a45fa405c2bf1015129e18784a702493e8e03e83da82030d343aa8f2b02023d2235dc6bb09f7005400880b2820318cc08042138426096c3fd84fb0f750b0619a82c09f0f025c0f94f3d868223ca598c30f024a3cf459846c18d82117c12942678482099a66fccdf03593c9e3ab82510601391e00a800b0139387e2a58f869bff1f14092464986521922039c0730295379e0a88153035d0ffe1ff897c9b9f0b441ac4dcb8a6e416a69cc3d3084e1072253c0eb094d2e9e0b4809703ed01ce039831b067e2e9c1ac4ccf8c7a1d925dcd1370fb52ede15f81ce83af075c40a4b93a136228629d88a096c3110c073c6090d61035607380d495f70c7c560c33d11e70b6c1ac48a18c86221636e87648f4b14ec40987690c62190c72346fb86760ba237cc5cf0b25189e36f87648c47001c059407380e6052a2bec3452309096612e82591b96078a074c30d01d108c61189135209d01ce03982eb974e0c7c8b942e9859e0d6212bd14b0445090e01f82fb1fe501ce039814a839f0cbc86e41bf860201ee10c807a80e701cc53941bd8faa1f6440a8805039d03a63ea87db102a1fcc0e8407394e201cc5d380e9037a26aa074c33f01d106f64e390f50fb61fcc3e18087062a2e9c0de8607037e27820e8c2e904ae078a0dfc22f0376078c5dc81e6837b01cc4e390f50fb61fcc3ea87f9010e455c57d822f037622145c940ab830e036c0558e6e81d30d6417782f11fe602ae09b803e80e702ac03989aa8157271c36a8ba7015643544d5808701d229bc311823d114209c2074c06b14de021c311823d04e22b041318b60815726ac5388ba7176e3e8c19f835905e243d43ea88bd1e16021c295811b062a1d2c3038a75141e23cc47b8a4f066e09042a682eb037e06f412182710c3e189c0e886a90d62194c210877311661bec37c80ab0afa333c07380e90f49090e2a68857119622f436286c90e821d2452d86f70986139426c877314662994329837d044e124c05284fd0485333e043827121ea1f644028315199e07741354ccfa1ea1f6440287db0f86021c18a88a104e209ac5dcc61f02b21ac487581b69143097c4504bb794e22e9c7d18a0f0c0e43d43ec88050faa0c541208b3114ea296c527854d176e1bdc37e874709b229925dbc337100e22f414ec29d0ee605e43298f2680e7271c50788f311ee27840398a4e974f0b6c5384215849e1b4c22c4211842a0b9c1084b619afa00c46ff444f889e000a405c80b10592cc60758dce95ff1b8c36981129017202c1a94125861e149407581249583021c8be90f49143021c87a875d22f909963ec880504c900ae01587f5802203e236ac06b13f1129e79e8268870f1b8c2c942718a560c5c57f8efe8457005c006809c83232cc45dc86fd174d05d60c5822a822719b488140f3860e079a035c0f3232a01aa079c14b05aa2eda047cde71b3e02d468e4081870e0f3a03fc1c7011e3eb2036c32f06a501ae035806d00fe02040798b60810301b4452806b85b201aa036c2d500d73f545db806b00fe01b40408191048e02040ba83230686333c70f80f3a1aa2282040c175048e044c1a18323050a03cc078812b003603240e38080832305d412383230686333c70f88a482eb0d0c0a9902b026e4422036cfd5176e01ac03f8b61048e044c4a683230686333c70f828501e603c4064806c8227044c0c8406da1ee006a035c06b176e3e82035ca7300fe43540358bb721e63f540368271114a01fc33482490496055c84985fb02ea0324253417581e605d4143427180da01ac12482fb02ae43cc7ea807f044e0324079816d050d01b65db88a500fe01ac5db824b0dca34e4035827105f609240ab90f31faa01fc11380c9012a181c35781b700da11220cac5ef22f501ae539806b21aa01fa035cbb7114a3f54879819506460a1436a807f01e203cc560828302a20324334806b0b0617ec253c7f5094e1d22035c6690506054466785930c0e45ac5998749038e085c274806b00351b56191828302a20a1407880f300fe032480c82250312006a0cacbb700fe1b9436a81951a73424c1ffc94d07f71e144bf41959faa01fc19190f3199e34e484586d50dca0c8c2c985ef0d521abc32883ff07f6025409a80f1019240641128195003543ce1a4807ea11705540a98222a1073a3c72781e11af901ae03581b49fd7062c1124fd5976e052a7c3c6fd0ee5387e12386e50daa43ca667c7592105043e089810f00352ede03f83191e292cce3ab912295e3) (ReplayFast.packedGroup 6 0x318c2ea8c6c8b3f221c0d2819b035200b413f8c7918a6167c6448889162a21ec1498c9f186e3d8409b8c17082232541e58fb2911306a40cd81a5110e09fc2cf8c89195a222445f85d30fe922fe62985c900a2060c3f688331fa231e417f82f905fa088c655889d19d2305c64a8137056230dc2468291193e0f2c57148b1826e0882444c1a9195a066c62987590eaa07fc1038cab10c3174c33c47f58eb21d5c0a885b50b25167e0d4819b034a167a3cdc1ff0cf1199610389d28b3f314c63c875905fe14543ab851105f2142c17e81510b6a0ebc7dd8593195a0acc2ea8293044632ac1038ae284ff00b43ac875702a209fc2da85930b6e17543cd85711c461a6465790a9193109fe13f859e8bc716f42df8c4c84ff00b43ac875702a216d42c985b70ba609fc3cd8c550ae20f0434c8c4e84ff178c13f879b0ae21a643328b1519160f04641466580020f0464e427f990241942cb85710d3209fa2f1c5e300a2199463b8c81207a400c63f46658f3641cc3328161194e1a6445f4665878a40f41ba8cb119720fdc45f86991935178e6429073207a323a2cfc59f1c4632322cfc5bd1c461e6c65783c11932158634c857084ff31ec1e08c7482c332841e08c9281db01546088c0b1162306202acfb70cee3e4462b8e491899011e08484411c95008e22384450d421a8c0508023008e33244308d9900aa350c07680a11b5a36146b581dd0b3e05846c98351005e0dd41b985b10a5a36bc3b2875d04be2b148cb8ab682c300bc0b0819f1af105866c285c9023a1fa43f181611f6a09540138d510fea430a076c445088e3dda02ac6a3008e11140508447004642e46644047804603b422390b90ac2111c43084450142008c02a86a10cf6011c13f802f06ea19942ca8d9b1af616f42f146658b2e21843328d730b7e178a332c5bd073615b46bb85e3a0663e4213fcd3d1a8a0e6c6a08f77005e41e41b985671a6e1d946a384e303ba1d7456e4047888a028422384210cf619942cd80470b7e178c2f38d45111207743f1827e808f166c6bd8d7303ba16f4023827e8ccb111422386651eee35b2332c67b0b2e19946b98d3d0bc701242f146658b2e111c33d85bd0cca34dc01685e7110e3edc2b68fb31a821d7c69a46658b7a165c223867b0096178c6b0802d20a615b47d98d770ebe355a2f1c2051f8915862238df884ff2b1c5418ac902c23ed41e98529061e009c13f83e0830b07746b440558d421114223867b197e361c2cb80551bf235c202ac561178621846bf85bf00aa178c4438fb70ebe35647d9800b0309015602a8d590ada360c829875e8ac321846bf8beb0736360c01785610ace01bc1b9800f08e23e6c28b4023888e1114351802300ce1992167c5b11e210b1641f87df2199008e22280a10d461a8422390431562008c6bf8d9b0b2e15b46cb83a7059e363c162828d01760e3c69e42cf817634f41c782d303322bb45664023888e111435086a3014219ec55885bd073e0b3c6c385970bce223c8138bc300463ddc6b142cf888e111435086a3014219ec5588421157a02ec1cf8cbb1a8a0e3c16782d3159a08e45a04cbb81760e7c2de80450ca6165c2f388871f6e3e5483a8cbb03322bb265dc549158e2a0c1e985291a72210c41c83e095db08e40ee822f1a6e0e3c10f82cf15d92af60338f77036d2ac68218dad1b0a366465d8ab10332364c1a8814714312ac66c28067036e35ac0ee80bb1a860e3c10f82cf156208cc55e4cbb873a15b46d34bc38ada360a076c44501421a8c35084470aa6332c2b6856b1992331c07686659eee06c2076cbc32086175c66185bd073641644438fb70ebe32f409b8cbb00960e0c8358487199a03b415790d50cca1ca436983db1f7146be2e585d703613f162df8fc490ab0c9429888549e370c8478d865b0ce512be25783d49fa317247e851978632465c1ac51ad948a272404689aca3573d142af51a9863e1d9a788c52d09aa3c428d3c63d0c4d2e4e313901d0c622e4a8d2c31f224940be1a587789cc718c46e6420d85b208325d9c78b1765008e011902e8a730ca429c406380c6398a3ffc02300050a3e3ff828e830b01440c243b3866e0eca3e9c0510fa51f5e18987d6a3470c4c09351858b4e46128d0c5b106f1467e5b180bb016e02fc662519d818e031465d519b801e001c04d51998bba164a13ac40504e9465e17a82ed0505465600a800b013d46060a891808db714fc3b6424b84961b6a8c7c51f1165461601a8376a3070c24093518182aa07d25a2c51b0a322d128bec1dd03b6368a5facbf501822f4a8bdc5a706ed459650f84c51441458e53084c514d52a6e28f851b0a322a6a8aaccc119ea0314684513b84920bf41259160903b0c8c40e82850506054489d4ee182a23b82550c51d0a3e146c55046db8db6116288ec3212239445e4278468954f147428f8519154d3b860a981ac9a3b3b24770839f1a391d862d6837084eb16b488b426d84ea09b2123c755048e1d828a9c13701c5452e53484c514bd44de89b8b5ca27f360c0f08e54a26f13145ab513190ae124a891c233047226d288ac54309251b4e0079114870f1b4c1c34297869a0a5a313c5370c4d08c60468625046106f608d80eb037a049206ec0dd0281099607582650249444e2488e1c85430c04150822085d30c7417446f18b661bc287bc2cf05aa))) (q (q (ReplayFast.packedGroup 6 0x15602581a7009201545ea42b18fea16d402581a718a631a43ac82ff0a2a144417c850b05fa054461b82b119123eec2ea82bb195a088c655829b0cc90ac60d3804917aa31a41ce8399193e325480b82b08587405c82f81f88567314c63482ff05f2088c655889d182e016c060909117ed0ac60608bf6852b21f40d4c137182d068e02c8c6880ab16d4634805517ee3eac02cc0c7192901560608c68809701240da805503521fd42fb85f30b9a17e42e5804b0ea61d545bc8b7b0f022dda025c2fd05f20acc0a885a90526042402580591921012e17e82f905660bcc1ce8359034641dc23c82850562012c6248c1f052a3162158cc71185232e414ac35104c22c420d1cca70096314202ac1a3035201245ea87f517922f2c17f82f905fa17dc2e685cb05662f74111805517b10a4e3ac87570df1081662a8597116906a63fa8755034631e42fb85f30b9a172c6308c8118fa1a243b88bbc834701242f081b482ff321465181618baa1fd2069c5970cfa179202cc2ff05f2088c6318c4d191a0156149820715d5012e14987530eaa2c9459b8785167101260cd81a500920e4c025805500b2068c06982fd05f20ac41c9802d05fe1d5c28887550a26178c25c87290b6a0dd42e9822302fe05846318c4d1862323464282910d0e081c1d08ae915ca320c22284c915cd05861cd839718a2319c651816103521a1c2cb903282ff31dc1cd8c7281a70e4c40887f5021240f423d80d318e6313425f8c3081a7204423d903d072e05fc17982fd050a174c2f182f906b2034c4438677040a31846258c7d076a39c2102c1a91892307c62c826106a227b20d4c05110de30b47388c3881a737041c085e480b301540258049072606940cd81a900b2081428885130982042481e846508f6034c6408c5b187a30a48318cb881a70bcc17e82850bc60be41588295189630bc6398c2318fe034c3e942958bc60b0c6158c4d183e316414a849104c22c2a161c293058630ec60e8c310b32098435a88a31c410b0e20487eb10d20b0c24884bf991e418c61242c385261d4c1618b2f16161bfc3638c26840b144428984c10bc60bf417c82b107260814642810918e631346188c910522123c1618b2d184a120c3a243818d0631b210dc69704132b6c581822d16c908161cd839718a2319c63b8ca702c2014410d85970d2240ca0bfc5970b32326c1e08cb08097012402581a918d2069463c83510352066c62981a518f230dc14882f905fe00b4024839305fa0ac484b822118d2305c10282f306b22b8202cc04900b20e4c732411d8eb21d5455e40558092012e1c990f8809306a402580550092322202ac04b0352167c33b81a518f2066c6298c6900aa30dc7db875500a2172423e8e211fa239c408e81ff051a12fc24390571955012602581a90b3e19dc0d28c790336314c6348055186e1d5c3aa8209182e0814024811d02fe086c2db828d111a32b2104c1a9033606940258c690b3e19dc63c8c5300aa01be09b8c3680ab1d643aa804d1b8e0a4473885b702fe1e6c655404b8b3e3edc33b81a503361d6417c875505fa2a0c02582b100aa16fc7c8820900de1d5c28887550a2630bc6018053070230f45588c31097201443948e710ba630e21c0cc350a22144c37b8293162a12ec0c08c31040e103461c42099f2216fc1048c2f18060e0461e82931c4206046188207077220bc61c43818eaa2044618805108fa3f4473881ff090e415c61c42098b7e1d643aa806f809a371c81a81831ce231f464081ff10c101560cd82fd05f2069402582b10b3e2a0c7db802d0eae1d5461582090bc631343af804f103631441c1838118b6121c39485d300aa315c605840f00a6313c1e5806e8413012c0cd8c2b034a312c17e82f9056200b428885130fea176462d820918a212ec730420980b20ee4037404b809616dc3fa404b833606942cf8a830cee1d5c3aa804b04123e447eb828d097e133c458c5d9111b12d439444cf9f6e19dc7388fd7051a3e4428a87570a22142c3aa8513099e1ca42e981371ef5133e2438383026e304225fc1a5097e04dc60744bf8b3e19dc10d827f826e306a104c04b033606942cf8a83041212fc13f875905fe0be43aa85d3116219e225fc055158d09fe0cd8c4d0b3e3edc62d906b18a20f1487c4209833606942cf8a8304fe22347b687f50afe0ebc25f8465206e121c25284cf18a1012e1048ab1033606942cf8a830cee012c09b8ac48097066c626804b158f04dc6054209833606942cf8a830cee082409b8ac5189a012c6054ac59f22014460843b598e601446254209826e08240cd81a50b3e2a0c33b802d076a3e4460d8293181d0ed660580bf189e0ed47d9420985fa0be40cd81a50566167c54186770eb20bfc3aa813704422b141048f91040e2af460c42098eb21d546058209157a315a562c18115c6302c1da80bf189d2af62ea8678950719dc17c82fd189231842df8a83056631c4149821b1c4206040248c63181a1d541d79089165231b432e8b26950719dc7db8a8318c62ac62ec87f4950731842048c2d0eaa11f47108fd103fe0a34243905718da227445fc1371819167e0d2819b03520544443859f18d2312463088bf18e216fc8398c6f0eb215c482c903f18d6174c1e08c6d0d0a319245fc5bf20e631bc2b8905918d61fd481e83c118ce319458a88898d0a) (ReplayFast.packedGroup 6 0x16d47e780430eb21d4c82c85710cf6012c02a8e23193242c465740558eb21d4c63590b118c9012e34c868518d9010e01d87f50bb6063c0c6818b0eb21d5c2da8fcf073e221c7db804318e231b440d8e49117e30b2021c39f0b7a01144438fb720ea121c4479027018e010c6fe8f8f08fe30a464e8bff01760fe481c8c1a80870114034801f0042012c05d80428097012c5ff881b17c5012e025881b194e405c64e404b986a405c61940438da6046405980d7180100ee02480431792012c6248055034e0bfc17982f90b6a1fd401d8c4d0baa088c62b8687018e313c8538fab03f22cfc16c82d50d52082201dc04900862f24624803b018e313a01dc04300aa31240248bc900b631441cf837b0fea16dc01d801f00422f9c60f83f9115e31642cc8883110e3edc6fe875f18b630ac2e9813701d900ee0218055189201245e4803b018202ec5f38c0b07f23fa40f8820480b716d40638c4f077a12cc0608be68087010c024805500b6221c33b8bcb023a2f3c0288e7117b211f40ff81610ba62f7481a8bc71f2204dc5e241618eb21d5433c411d82c2012402a85bf00862f2c02d88870cee047414687570eaa2f64738804d178e05fc4588bdc82ff010c0248bd900962f2c02d8887040e015434382ff05f2088c44a85bf034e1d543b882e5160a2f5c85386ae823f04dc5e3411d830238840ff8207179e04745ec40d38eb21d4c33d86990d222f448588bd680b7010c02485b5179601542df87590ea6016c82c857117ae19ec34c864b07ee2f4202dc0430092012c5e580550b7e0e4c02d85e50b2e16645eb8bdb214609dc5e883a117a5016e34c869117a2428c5eb404380aa016c1cf80430cee221c3f690270096034c08f8fcd18dd047e025805500861fb48138677110e016c1cf80d301820acc08f888317fa0e041398cb0823f01540258fff0ae2166434c8ca5070209fc64d40d39152047a02dc0430cee221c3f6902700aa16fc02580d30346016c08f81a9192605fc1d28e2280b71fd402d859904f231bc1d2856083530e9c45441a38842068c2cb8279023e1a5c2b88393074e428c65041a38b7e068c6e0811e834716fc10d81a303520ea4631421b8bd2428a0d4c1a307260ea41598c8a834716d417f82f30a16144c08484b3090a07e415840d3808619dc44380550b7e012c0d3815104ee00ec2da87f50346016c13f83bd20be0b6406981a90d2217920d4c2ff05f2322c0d48223195e1aa434382071605068e2cb859918de323c65880c1075620345fe405b80b60e942f386991111016e6328c830baa326434385e48087010c02a804b034e016c1c983a5074e0e7c0d18277058605b40b782d902ce0b54021829504f2086a14acc651f2239c414a421b9f1a07fc0a8905f202e034c10d81a901822fb210dc6a90435034e2df814f0eb21454288850b18c631bc6358fbb035231c463686a90d6a19f4069860f130a21fa161c2c304fe3192161cf911ce20a5413fc27f167d0a5664c8c83105e304a13fc03b05fe0bcc16142798b2e16646588c9b214e323a13bc7570ea609e439d86f08347319c738817e80b7015402581a70fea09fc02d81a30baa3dfc63641a380b61fd47c681ff0eae1d4c6318fcd18de09e4378811f0e5e068c2ef411f8b6a1d5c3a982790dea120c23c8c211b6a319a02dc7f50086221c7db805b18da17542e98c6318e23e5481a8dfd185a319c09b8c0d082202d4632901717d5016e7c681ff023e303402d827718c9016e4479027110e16fc02d847f17d5016e7db85b5202e3eac03a8c6718c61d7c604805b185909de4479027008609dc0618beb04e601d463585971b66318c02f80b284ef09dc7c78c2084ff010c738827f052a031c64c429584fe01543fa804b0ba603041a882950566400c1c083b504e615845f843b58ac2325a1c0c5b50eb21d4c13c816719622ff42028650852b015402585bf00863f5c7c8827f0fea174c14a8f8d03fe0d4481a80c10eaa221c7db8fd10dfa19d41c082d902ce0b5456f822d16d90e0602581a7076a04dc1c08bde876b2f8c1c0c2730d610d460638c9c83471d54813888f03450a563fa85d5018e320a13fc0431ce201547c887f50b7e0a5444380c106a217542e9827f1822324481a8137186109fe3fa80550b7e3e440218e71052a221c06083510ba63edc7eb8f8d03fe012c02482ff05e61d547e886750d4209fc1c083bd202e2ffc0fc86fd167e0b645bd43819f22329c5fa8c15206a01d43f28c3484ff16fc3af8dfd04fe30f21a8cfb70b6a30645fd90171f5601d46518c8d18121d7c02d8c38852b010c73887f50b6a00ec02a804b034e01243ac85150eae1444285875302a20acc14a85d31f7632bc646905f07ee328c3288883223232dc39786f0852b0acc0218e710fea0d442ea829486a31fd42ef90a7195d0ace348907a852b1fd47c681ff0eaa177c0d1c6610ce9015602581a7009231a45ea8c5300aa068c15987f50b6e17542e98c89195a21ec61b83510fda0a521a8c833018237f45fb9017193d0ace0d180550096069c0248bd518a6010c6348cab1ce21fb40608bf71066170c2da90171f56327c644875f056630da0d1c04b034e01240d18bd4856309dc59f41a98eb20bfc17c87550baa20bc110867880ab0e4c02581a700922f5463485b5056201546448399192a12cc5fb80b70351)) (q (ReplayFast.packedGroup 6 0x19322b0c791125d075e46888cd04c6310461f8d6303ae3962096c8f90c2e23fc16c8485025a23e41fdc7910f16264a096c3fb12f900c630b88ff01f20b64242814b025a238c01889070ac22222483c61711fe03e416c8485029604b447188f9111322244bf8791132523e630b88ff01f20b64242917891cf262c3c7898291c71d541a68f2a8c3b18744bd48d58f26260a468c8d11d6523366fd8d4b03c2381228ac42f0a29185e30b8ee11bce0f1c47146179dc20034009909e84f314fc13c4561801a00642b0460f8c1e262a07cc33f01f1054e16d815285e711c485a40f981f20bcc46687550c2e183e307897a8c2f233417987531315183e3c1898e81f3239c46a88cd05e6003400b80f90292026c307861f11f224fc0a8891b010e09c430b8be491f31d4c48148e7925a0bce16d88cd05e60d6246ac8cd05e645a2468c8d103c2077c72e48d19ade07746c548cd9e56233446883571bcd23460068013219123361ab8ee091630cfc18f8f2a913b0c6c006815502a2005c6eb91808c97192c8c04485919a235424288e711621e143c7889d11f122c6119823f11a223e486a88b0890b121448148e782a60b6c46f40f9801a00640a480f8919b0514466489d920e15443638e69113a0cbc1988932913b0c442a886c7113a1f144118353057e236244ed15f024a239c44e90de82a7054c006801302a2337c6f34985888e4482476c013002e435405948bf84822cc245ac78f11f122c63c28906915314b4271856e890b1214273800d09c616141bb489d89c623b2242c1450032003407c84848c9f11042b744858b0a003444e83790a62161400686df090a193c28683751147111c2b7489d8a62154c2b78441112e16140068376912f0fdc313422b801a005c04d86490455193e2c785851b96189c194864e912b241c3c28902911b154473448898f161e144be488392aa18763c8898a8a1f1c1c3808f8b0c4d142631585091eca14142878f4905e21872284c2ed05ee3d24284861c90ff44046ea487d8e321d7a253c2bf094d21ee5b1919f233a334c0608d3e90df10fc2178a5090c3156c4308f9f148921862168435147920d6113906f04412076113908b0191081e10390ca90371524215837d083d1fd67018df7091a38020e4c1c91cc51f9629083e68fa71bc43bd47a1802a004440e479f8e3242b23ced15d00163eca3cdc08723163c023b6d00509091d7e2aa87768e8b14c42a7856f0c4e1b7c788879d007242a238fc3250ed10b0e2a885310ef61bc47b241ef8a4a03ac16141eb83d607bc18046f98ed214143bd8f2b21351bd6194902b0a723d2431985928de3174c7d38f488d8f1c2c87046a180be0e2a34cc4e70c0a1cfa17ecdcb0c4e0bbc1768f790ef2199c7c542818c0e1aba13ec2fd0ea60bcc01d82810de907f62a781fc83db00cc0f6827d1d69091e39282470e3d1a1601a827506f216c43b64665871a161c1ed41cd9eea001c0e6447b88f63e4a330c02f06e519463ac87530b46192a307c03b0c1e310c5f581e118d517ae022839d0bd5010e0218c9517aa0e64644461784c62f82307c03b0c2e183c623461783ba076c5fc460f83be2f922fccd071a160e5c68445e3971a1e2c5a544cf8e22133a2efc5510eed0d1e1a38f648b870cf479c45b785b62dca2d4c31f11e5167e0f081db1d4515ce16d91728ac314fc36f80ff026909de18c82768a2b15142af4231862608c2288c03b05fe0bcc0fa450b8c4a4122267c2d31cdd0d4618c8350897f46ac09244b38e624072241c83b10f111fe41c8fae88db0d3c03844098ca6105a1dac34d0e110e060568d3886a30b5c1ac42f98c7a32ca172c3290c7e1d9a164c3290ae50b0e092879f08d906fe12981be8567109444b42b18a6e0a5631f8d3284bf35346a58d4904be07743b142858c7e433a13fc3410e1109e6195813484ef0b2470d42738a762bc210dc6050d61082616c8167050d081e69c88cb0fa90816314904883e3153c25b41a98a623f1a0d1c6f50e9101d603a8e92833b153c25c418f9d2e39440f08d7e83030cf47e0417f892235720b0c1db1b51047e2aa8516823b14ec3b4410d86363cf2076d15f01c7022414c40d38aa2437a03aceab092238b2037c6130c2e089a02dc57f0b0e193a02cc70d096d0156346810c80973d1c2af40498eae1d542ed82a70e41010e7e18bd1073e320a01dc03b00aa0e4c8218055008600ec0ce8049179e32241d283a71906012c642405580b60154021803b033a1d643ab82fd0a2605442da87f51f9e01640c78c8d1912318c64186870ae2223c813847f01762fb460883f9207201d409b80e31f11016e02a8043007605442da8059018e318a02cc7590eae466202ac043007601245e785dd0fe9010e02a803b033a01240218bd517961d643ab85b50fea034c7e785db17b22f742b888871f6e392440d811f1789012e01d819905e60bf41de804a80ab00ec0ce804900862f541bd819905e60bf41c98fc307362f445e9804b80aa0422021c03b0332067417982fd0086012c1c9839d0732042464f8c9500ab11e423d828504fd012e01d819d008631a402287f50bb632b402588350f7201a400f8bf700aa327c3d08465018e392c1fc8c9480ab405c02c404b808600ec0ce87f50bb632b43ac87570b6a3f3c6558e49103601bc60b404380761d643ab85bd073e) (ReplayFast.packedGroup 6 0x236a427c4f311ee213c48288af8f22050c470484f865613cc47b835b06be22bc37b911510b2213c76386c508d223bc46dcdcb120122be457890509e623dc57e89090f161e1c470890111f646948278684915f13cc47b8783203a242244ac53711291f4e2ac87d2885b10b44a34685865614fc3428279007222bc1bc85ad0db5235e3c5895a90af215c37b911488330d6c1ae842f015a157c420841891a70d7c1ad897c90930d74044852907c113ce0a384f311c120a61af835d023602244244575853615d23bfc3d700351db63bf860c8977153c25d44f392aa23a43b684c312c2111448084e311ae241427988e51052137447884e311de154c26184f306b60d74363901d1cd2261c475805d11b61cd4469842b1cfe02b478482911d6d235e0a2835f0c7a215430886c511de235c0f788ce8edb25843b6898f8aa6437a3b6c95511d11d163a286df0ed9258647d84f312c225541af835b06ba1e2447488e5121223ac48083b511e2028c80e85490ca61bdc20b88450f4e124c4c7878f0dae24124b0c43d086225824c9c389071615fc0038374931f23bc26388f0853f0dcc1b88007053d262e056825a930f404480e497d8f923d9a4aec3710ec216c43b2495592aa13cc21988e492ab25544be453386960b0a279c97d12ba13cc210895509e6110447444f38aa613cc4c185331209260e298856e92fb0514467453389e614cc4be895d11d225544bfc42711d525f629788168a670514299897d124114ce2a8856f0a66233a4bec78512b925ee41d83e692bb051c470495586ba038e75f852901c5212673983e090531e14484464f8a5e193a279c4e7120110762a288211052232c424841d09e6157a452c8a512aa1e443c58bc092ab22944aa8b6a92b310bc52a49558f062db24a8c3fb152d253618d88f28f930d741af87c8928318c400d493f8a621cec39a876905da406a499c9fd057e289a471c05f1f2d167e8be859e91bf1a9479b47278a6223547a4876505da0c942d88727203523561fb8760919b190479f48b7837608bc5da48b58a5222ca18ac22f037643fc87483148fa70d0418f853b0fa522c60358b129157218c455489d93de26840758a2e849b098c12646cd8d6a3012126c6cd02c90036006824c88b3003422c42fd801a0bf23e9c00d0fa52256006889490ff003445847d1801a23323d2c00d10fd1e7e006879e8de3003437846f5801a1bd2161c00d05851b5e0068b9285270034149464b801a2b621c3c00d070d043e006810e8c3b0034882460f801a1e92089c00d0225164e0068afe81ef003407b40c9801a03222c7c00d218916160069100868700341a14561801a426a242c00d21c50ffe00687d087f7003484943e9801a43ba142c00d2051055e006904482ab00347c54153801a41320a8c00d1f0505260068dd0825b003481f40f9801a1b5a026c00d07d1006e00685928033003400d4017809a4202009c455116d003600b800d02ae005c006801300320a1446a4019801a121200bc017001a054c0a54017825a004c193800d002e054c4718018802f04b4006814307f500360968013001a0ffc0a4889c801b004c07c800d0b1e161419380990c95003607c8013001a005c04e88b5063610148c040f98026055407c8f2302a1121600980190c3a052a0abc0130636055c096860e87ff158446f4151890a0ffa07cc15502a242ec07c492f864a1bca46ac95511aa25ea481c08d22724332473c54f09ba437a45ac12d11be22d448143ff91ce255200cc01907fd228e29688a29107139c86f461d864e238a25dc45709aa12ea1fdc8830c3a253200cc3fb00322572496c6af0c261ac2126c0b1015e006c087824c9237181c483c1b5005a06ba47fc3ad105523e6243905088b314dc36f86270c6e18ac3b4873f05de17bc22c85928db70cac36d45a58b4a168c3b248a389c2228a47ac37506ee23b61fa83eb08e2145a08cc00b000e046246cc78b0a1f1e0c51442fd8a1e1b7c17e459f8b3e3602444c42f111109f63ab827c83d700ec0f5409f8a5a027a0fec4d503f9234618d8f148f43002c3d042f785ee2342405c03b188506f618981bc81d30c4c074434382e64362147c829051d0a861a182a08767152c1d9433b860a202a16fc5a321d5074616f81d0862b0c54876426d807609b2174c33b05d10406194810091a30bfc89748cd8aaa1e7c3bd48b18aaa225618f83410fa71f4c7d2428586520a120abc15502ae1d541a083008b231d4c80c458b8d8a129a142c63f230108ae194828483f70afc3eb412d8b16225400983290b2205540a8812d0c7e07ec659822a912b004c19488e2825b04b40394889845e02b48c7412d825a25743c389508c9b0c3c86545918b2223fa30bc43922863afa2c8c8550909162e3a988b08ac323fc44a834d0b2212143aa85850b16055c88e801283af11540f741d38236208441188150f8a074c8d14135845a0d4a098c53b199d027e2a784d50add004e07c801311bd00c639a901c80331e0c4ac40138c2e23fc07c82d9090a052c00680170062004c397901d00320cac29f8135013e4494537812d8f261e2c4c34019a03a2222009c0310c2e23fc07c82d9090a052c16982bd11f204b4471813111ea402c00987911281004e46c8559069a163c2c28013003205441978241076a04640a085610472073c41081d711da))))) (q (q (q (ReplayFast.packedGroup 6 0x15de044824886bf43d4056881e80970d7c1bb4005809600122aec04b0f31148e025886688df012c3d1446b82e2051c51044198636190446881c10d62069c0fa4391888a19048b342038c3e43f20bdc5230d9243ca0b9c3490281025e1a48641064207040b982031666144404b83fb02f62072193c52f0882139c7e342499e0e3bfa0b8ca65072229ac3c88a2081e30704193834902e62ccc0b883fb044e2074078817b0492144c8a94099813245121f3c233066206ec87390dc87232994535841907ce43541c844698a8a293220cc3e7083229a2123cb33048d10b65c7888915a510664ef814313522934444810d13890f2e1e5911087cf29ac3c18a6c87bf2be45558ad511122e421eec6411f510e463c68a66852b14fc14a42698c3e240a072c6c50c3e09a40728e7a86bf002c231435d89c6437a1adc79f121d0b162d883708097012c48040f98a6e03e43b2404b858a106402587831209012e0258908858b0b1402583dd0832147c18f904f06b61f6c3ec87df107621441ae897106be0e444b3853b15e21da44a186c508dd0e461ee8419086a21221afc2c5209e012c1ad87df06ba25c43ec88510eb60f9c1ee84190a3e15ec1af85770f2e23247ed83910d962454234439192e2106448a846a86bb0f7420c851f02360d7c1ae874d0a8e140a1adc2c5209e012c1ee841906b625c43c3896d234a258c8668929229e193449c435b809624241ee81250832147c08d835f06ba1d342a38787103220dc1ad893d205a2bc430f853b122625921adc3dd0832147c2a3874d058a46941ad855d105223a21add1a507ba106428f835d06be151c08d874d1032213481288750abe11a436282e512fe3bf449342c587ce2382025c3b507ce0e4420c878d0af20f7420c851f06ba407437b835b1296256c216804b10a614dc31386d70202187c4a28925058a0f7a216c42d08310d6e80e86f70af223c42f2890480970f7420c851f06be0d6c02591148bcb1dbc1ee84190a3e0d7c1ad904f122a44543d38877087e157a2bcc57908310e4620c83910af3150c2a288d6872323ec1f3876f07ba106428f811b06b60d741da901d0146163c38386530c020e442bc87c91086179446b842f082d17961ee811b0832147c3e488430146194c80e86f711a6157448688ea8af315e42bb835b0e961e5c453888b0bca321a1c8c3911ea6017c7e442898e160a24286862b2012401c333866302aa221400d462b849e41fa1f3c4190f1624241da84190f22241446d84190f261e2c1ee835f06b60f9c4ba896d13121314235893d15e240b429d8965203a028c37b8613222a158442c85390f8a433449543e791b610643c583e70c56213c17a87cf08d61b0c49147cf92521b0e29c858e8c570bd43e7884f10e624ec17a862b203a0f7420c851f06be0d6c37b87010e0e44540aa885911ca1d92315c41907ba0d7c1ad853b126e433442b87d485eb1d4c578902d064a1b8428385050c6e18ac37c856105ea1b0c3bb866702a921ce42783dd12d623bc49c87d515e2433429d8962909f213c20c47cf91e20f741848419109e10642a183dd0a3e11ac47787d510e6049c866855f0106258c2109125114218f417682f10f9e45342b0877a91df10641af835b10ad11ae20c83dd024a03ac3ec885108d50f9e20c83dd06be25c44bc84c511ee24c41f389670a7618f457888ef0ec923de1ee835f05ca453c477c6c503de250a1f3c3dd0832147c1ae808d219a1f6c3ec883b10a20f9c235861f01d640b44a148db88321e4c3c5879107ba147c1ae88ef132a262429b8627234e0b2430f89671262023446d90cc91df10643c988ef05fa23ea477c4190f22241246dc97b0fb5215e42b901c88b3189c26c84590c6e18ac381c70d0e06006a087c1c7021d233e02d908c89e7198c284446f87ba0d7c075846e81cb020c072827887bb13cc1ee88f6915f155c14281408db718143a3861d1f510f7646783dd02861b6a427c90b11dd1b6e3c588e087bb24241ee88af11b62bf448841e986561b6c0f4884f04f124464ca896f098a24444c648db915e236a48ac90911de09fc485c4c511e1235e1a6870912d1214e4a584c512910f761ee84190f06242c0a183dd0832235c1ee84190f16214a235c35f0a3211aa36dc03910561ef436d48538832242c1af835d122a251428d8ec71966255c362861f1de2214c4a4491587ba106448582f90f0e254a427c2750db50f7648583dd109e263457e899090a711a4429883b122710dc1ef487d8cce21f2487c55508ae0d3414291070282410426084d7105d213e427814312ad213e3c8841989e623da1eec90b109e13cc1ee8909121e244c20c897304fe253a20cc51d076a10643c68974883325a42a2841921aa24d2489c97704fe256a487c90f12230ed44bb490f8f2213cc1da8972921b0d6c1ae8545082d1a1622f811101e23fe21eec3dd19662bf44b3863d13121a140a1895e8d0b13cc3c9898087bb0f7477886849217213c2798917122a242c486878b12420ed448e490b909e2454485892104fe2472485c4f3122e24442a2884f122a0d7c1ae874d0f061e1c48e891f1232413c18f91a512262a6c4878423128e11a4362876905ca1d9c48580a10c3e022c73c8bf317de137c7c2494789e63fb448b48e58d8a445a427c8cf09e623dc427851911de147446dc9050656) (q (ReplayFast.packedGroup 6 0x29da487cddd016e364230ac45d0cbd01f603e86148177377474580bb1a111c8622e8720921b06c48d78f5c90ef069443b81f691f705ac0d840339e7e00cc0fa4573863615ca00ac4cb063623ec8b9400b802a002c27d88ae8d231d5c31a85108d0f00bc8d046819fce1a0477486871ddd1a0634086911dd5242e0298dc89213147428d8a48920b1abc49686789203050c26548fb85b6132a0d1cf4f034523de50a8783142d23c64f488ef8f06279a475ca3b0f0628e22d7c7e302bd07e60fc85af03e5143e28986c10601142622e86c10cb6006a265c4cb144e132c284864911ad14262658a270a1e132c284878b11ae0b948b786d914fe13cc3cf801b0cce1d7a46bc79114f9143e28488d70996156c452871d0a1215547348a270f222cdc5c58b21160e0cbc15f830504660d4c41080a311962e7432985450701132e28488d70a1d12fe28f84cb097d143e287807091c32364515450f876a238428781211e85238628488bf11af44cc03848bf8f161e441da8a808a13142432488bf076a234e46b87930f222eea45fc8d30f261e2c3c88bbe8a1322fc4708509119223ac46b450991c222fc28483b511a5238645f87930f161e444708bbd177623ae29b810091c31e443c58793117e14241da8bbe917f22fc47088c911ae23a62ad88e595fa052a470c8bf076a3df246dc787145522fe2ad87930f161e4446d8b9f17122ef45dd851911c222fc0a548e18e3a2cd41948b99173e2c7c57e8aaf1d7e022425387db0d8a20ec101876691b71e2c3c983b514f5235e5b2878d16d5234e46987830f0e2d9a469cb690f1a2dba464cb6d0f0e2d9245fc8bf076a451c5df48bf97762bf45de48a7805e0f3a445c5551cd1221637285fb0e9121de0148fde90e7173c25e46458652141c22e87690c8a3d22019c0331fb9219e31f862690af292c500864d13651e8e15f88be81231e8c048801890a7426484681c503f12146389875510a2094c32d879e90a315fc2c1858104a63ec2427cda51a4a02d46f6467d9a3e348c33e8d2084a309446d8484d846608fc4f148498c323e8a41fc93314251f9e0b38f0c85f7141c3f3426f85f609ba31ac6470c6a006a3d1c7a3003120de22e86b7098117fe50b82bf140117d62fa85ff003520a6217843716fd1e8e7ec8fac8de7410c4178f388c8b191437947998c7e3ca2365c5190d951e5e0e081f28ef310bc21b8b428d97146c5c046c39fb20c022f2cf550f061e1c53c443394d211ac09383df867e16a21aac35505aa3f4a008c011000e03fa06cc53f01b107b6533878714d905765d587871761049e235812702ba0f7c53484450a62154c2b787b10c7a0be43b2912505da1d4c45091a709ce1b4439d87370d4e0fec219919b03da41c484881b302823f3c1eb84808867101c1eb8109207a3f3c0d943df88d6049c0ae83df0f62288411c89c487bf049c2a986c302ba0f7c510846b0f62028429886cb0ade10cc2738a68886729042f28a6910aa138c4d480fd146210cc6a789f701d62962365c46b0f6217942988421088e008c3bc87970d962e0a3cbc46b064a1bb446a8f488ef31ec42f280230842215452086cb938a26a445a80a514da0ccc52686cb116e3b7c4ef46c388d6049c0ae87b107be179423581270f62028c01181a914d219ae80e858f0e5a18dc308415d94ce28843cb846b024e0574534901d014614c42a988a1064e1b5c380842d8ac2012c818415d94d2299c21687971482049c235842d07be19ac29887a30d8e21540ae823f0d861b2e4d489f7141a07ec4e246c3847e0b9c1978a9115763afc89a86ca8cd719ac3bc823f0f122aac57c8b91015a185a335ca410a6204044d489df04622712284c3291b9510b65ad8b47024e11ac0a28a95169a2d7429480890a622154586864d0fb620ec87e861f0c4a3d241948abe87bf0514093c12714c905d631f82e50a721b444a841278d8611ac0ba83df21aa049c3c58a6c824f0f7c86a9125060614ec31e876505f2192454a8abf1ede2d3428f8087024e10bc3e28b5d10ea22848d386d10abe2d541fd84cb231a2cea1efc2f90c9214243c5842d1142163c1ef4509952a2afc3cc8aee8a0b19ac2848e690a0a431c383870108de0554442442d955210b457b41758d8605d40a5481f8a8a0f4c4c547f78a7215823e7c0890f933f5475f417588d614fc65982c90c3e28843c5817487c7146c265855f09060f8a0bac46b15fa2e1456a8bb1086e08e4183808b02ae2e447d7883f0f8e1fdc8bf80cb03ce2be405281b9069219a40ba446f8ac240ba0aec309060a2a2a0adc15b02ba11ba3ccc889169909e629c80a30e16407206cc7a306960cac3a991470f323b1c65986d10dba016c0898c07200e0364129919504f11e661958ec71142183c36887988f4714e437a902b0f33044c383902e8f2f1e2453647798f122e12385c70102251b2e045862503cd037e35e80de8d871b0c3658b59174a1e245d446cb8d861b2c3c9878b17591b2e5ad878716bd1b0e0a58afd08d518ae872866b0696181c87d87790e020ffa2bbc30f024d148e056857688df11bc29145018a021ff22f2c5e50116022454245e5959e021c54e45798f1a01ca235ca6b02e211ac2bc8a410f0a1e3c5348a6d14ce15ee06984450b1e12cc31c86b08af31e143c78a6d14ce22340a28a4d13be26a405684270466) (ReplayFast.packedGroup 6 0x295a390ca51235a1c84386445993921e1c4e743e3939629dc3128a53209226ba0abc0150016222c2ad86090f321e6c52b89cf0a8a022c53f845914c6052c65981570c3e0f8c81d8a3a8f3718243c5800b11161e645138459143e00544dd808b0a8e156c0a58cb302ae187c1f1903b14311e6648a88d9117e28aa304c01500160d240a187990b52294c38986090e411e660a1801511161e6452b89cf1366081454047998f06273452a89b101164334390c7db107621b2267c117099d1c661778b4e8e13179438481888e27272c86689ae8e1b272486689ac8dd743f452b42d585aa3c52361c6691fd51b0656f878b1585175e56f878715b5146633485d68293156c4648bb30f262ef2005c149001609fc28c453f9e8a10621efc9e90f0e278a005c1490a320f7c00588f08a332794005c00b0a32146c0a4853f0d82413c51f46c1801605240a1851b0a3e2a7a29fc9090017052400a800b04fe1b0c0a4800b0d821bac43f853f04fe26bc4448a528dd7005413f89ca8d830524005827f002a272c11781bb0aaa3e94329871d04fe1b040a1843715260cd440f8aa28d8308bc0dd8889089a18a452a400b801605247a086c11112295a360c015139d0b5e866808d2315002e3c3800b148a05240a1814900161b0437582d70e261c340dd83390e9a281c4f889a304820c34328471382921b0482d86ea8e1b00544df46eb802a002c0a486c395a2050c54f888916f91b0600586918f062922328c11b0fba3bf2005c00b02860522005c14900160f7c32842d78dc245ac81682d702aa181c38687408ca31e0c00a865114aa22244e64651954a22dc544400b8016272c322c8b714a518260458089150d17c631086251399175e2f886ae8b87269486689c08b47269c52e82311385141611c88b481b3141406c426f864209ba2bcc5a311bd15064698ab28a230ca43cc450f8cf615e2284c0150865132e1d78c4484bf0c3412f41d38626074a147c307051d11fe1a4881c889b0c4c3cd44198a3e157a1fec793171105261fe8a3d085e05221f7c4f307dd0ff621b814887df0c9412c81510a0e1d9c31b81550f3e2d221bcc78b10510bee198833315e5096619281510ed108ae211843516a108a63c58a7e82930524114878b0f2208ac58483b5160d08ae0a487910f1608a4540814906621e4411483b501462e745c586530a8a0f4c2658add037608b44c54229829223a43c589e902921e2c4748a4b02921e2c4748071099632cc30f8a57139e08a4045847f0f8108a60f989ce83f326d4866899883e7022c117917e83cf079c0f5c85b0abd069619286eb0ecd05260d28149024228744ea8a1b15fa3d0c00a88b71375069651383b511c105264cf8a1d029227520c0c3b5144d052600a88891375024650482bf13e500a6014911080a706bc73281b4809300bc1bc40158092132c00588d1067a070418d90d7002a23347c380530d221064064855707de0ff47ad401589960c6c00588d105aa1bec0e0833d0ab6143c02490d7002a155c0a18091015e04dc019863f0c5e0ffc1ed87570602145c0a4854105f6130426b86f2812323444458181033208ac48a404983e60122029c31b03823e1c79a833d1fc2060404885d703323c9c449801a8093156c22684cb0016234418d8053015e050c0249095034a1e5a024c4cb0636002c0e0855b089a1bec4688053067a00540a1803303f2052418081eb0ca201240d841f9a03a24420a4c2d503820c6c35f82591c8e1e5c0fc81990292170a029c31b0df6070419e88d105aa143c7f081810bae067c0cc887b112619c43aa855504521fbc723400b80a6002c0f983598c822d82114c77b10a23d92005c4cb06361bec02980150ab6155c19f835922ea002c11486410a221aa435685fd0be6069c2848f2103ed08a602981f3802a19240c4400b863645d419f800b0aae1bec0f98675123a41f432082530a222e9c32d83010cf2070c2ea8285204507ce18d833f0016155c37d877b0e261c6402e825910a218d432d8ba70d8644442fe88fa80a7132c0f9805319de0054114860922da0cfc18d891706b108a6265855b06360cfc1ac805319de005422486ad0c7e245a0f9c4cb002a014c677891082d31c8425e4053899605a419f862309f60c6c0a183591fba08a402981a51fb207ca114c1690c46132c0a18fdd063645d419f813706b2155c27d80150452407483e90f70cb619e42ea84c108ae191448b422986361bec2e9891d10a61c4c48c866303eb17f400d416989960c6c37d81690b96421c265855b04521b0433c81c509960c6c0fa81a722e51b061a086630bfa1f42114c511063619d43398341045207141ac86c1221624820b4c4cb06361bec265831b120245cc0b4822910ee184c31d863f0d86132c18d9173002a245a361c3410fa105a6265855b063624048ba91731242246483e831b0aae0cfc005814121ee0454486803b02d21b0a48cc3410cc624643e84921863619d4226855506821dec43d8e4710a1247e2ea890484530c6c33a834106b208a40d28892923b3cbc2e990548d830c6c33a844d0eaa15541a0887b06b208a43f782d50d82196a449c1c51125246602e88fa922f29f43c18f4c922b29fc3c18a7c845319d484c8228831329f43c68a768067070418d8032812306040c48090922719544ed411f8eaa047a488ca7f0f0e))) (q (q (ReplayFast.packedGroup 6 0x8c43148903062a26920b3c16713762754121899f219a1f6c3e181f31439090e57e8a2882cf059c4f389b501162bf40518023047627920b3c3310146194c0a285e3004608c40dd822d02ce0ed4093823b026a295211dc66b035108c62f189c1132e08cc3e441fb9e0a07ca0b3c22d0662294c0f980ad04861efa09ac3d3015a109c2a4825a81db1e1452540e58f0a273a019c1c106361d4c14a863f0a220b9478a80331c8e0a841aa408d811a290c0728a730a4e050c52789ab07a6109c07640e585d602360488a2314e2039404681750c5643c4539408d826a283c0728a711446290c04889c721aa29d40b389f92326451c81686ed1356187c52d808d219a1f6c527883b07a61f920b3d0d514ea464c15f832f011608e40e787d7104626ac41c8cb31de2187c52d85210be104d60728a71001a0242072ca711446290c4f080e514e60c2c09a90f1141e1b541da8a65149e1524051865306620afc1198381107a0d4a09aca2322ae43c2072ca711446290c048823b141e08c4198822d03f629d43a68167045a06ec1838331057e090411a81351356208c6598ec70fe2200c07241fb95fa0bd44d581fb13f108ee11d9133029508ee1448a75138e22dc52742358a52023407487d68463271c8a7913310ce0b944fc89ab0b16296a0b3c9f9228e40b413489aa829b14a4312808d219a0764159409180e6051c04840e18cae244a048c16701c202445228a251392053453b88550d8e27ec508832f057e05144d682390fad053604889c9144a291453d874d0666053442a89fb028a26b438691ad0a521f543ed87c51076208c11889e3037608b40748134846314a408d885513f60ccc3a690dd057e28442678a670a9629441e990fd1032187c22a862714b9053653b8091812205344dd8a1b13aa08c47ac414d812205344df89d9046a21544f8878914961b1c50382bf026a208c3e281451346049451f8dcb0c4e233c4484235948e0536048814d10aa08ec4da89b7046a0cc41828145132e3dc436389b9057e0d4c41187c5024a168c6e5862709c6224477b81a884770244312823b028a0b5c2f180a11b0e016c84680a285af051404886bb04621e244d9414d939602440a6853913c9053657e865a8123024450d89bb0c4a022c0a2899f0a5216a48664091829a215404889bf13e20f8c11d82d71346021c3c48a4b0d8e0d2c80d8a0720021bdc19782bf06760d4c173c103104e3c947e442d781b216aa048c14d10aa05142f1823f0f1202444cb89b7139e0ca430b86c70696406c3ea80a513721bdc403882d1f91024611f85e310aa189418385330d8e390474384390ca6049c2e185f50a52433416b87db05ce20ec1a983e507a602422fac99b176e26722e1c4390c4a178c4108823104e232c3e287f10f86226c2e181e50d3a0f4c2a480cf216e105a299c6250f12178c4d98529219a10963ed883b0dd505360a6865a865314a48c1414d948e14cc19589cb0e2626bc52986250fb614a404683d3084a0532070c167065214c40708a45144a29dc3d986df1e92297430f85f5028a26b22fac52101123afc3ed883b21fa29422d5c7891495164642a89f088c70dd400480070cc9094e35086f88327196448989e881c3059c19485311e9218cc3b486210d7e372c81580e1046e16ac0b3853106e21a1c72584e70bea205c33a86bb0752196474c8eaf1a0242dc72d40e18a6240ac37a83291b9621547a486330ed216ac3a981c1069216441a481c10aa620d4057813707b6145c070825308c60fa40c984dd097a175479c4725933e287c07589ec8df3175482182248d7f188432d46bb93aa1e244f446598cb2195c52b465b944e1e2453f46218c12059a11bc237109a2752304c531020117c687e8a4e82cf01cc0a381668bc7022c04489968a7308c44d741679f42059c29c8a1b144a149c3108145133e457c04485a98fb620ec87e8a1c8a731e3c0a289ad148a3afc3ed883b028a26b452280890a4e294480083d307c1059e7d08539149229e45148a7d028a26c42948167139a17c4866808d0fb620ec87e8a5482cf1b1c0a289b106120ed450a832f14f2292411f8ebf0c2e1f1405288231f920d4c08c86d3057e02744ff816706421e5c4f380ad14a916860a289b08a73108c5158a7b086b1e3c540442388461e043c48a28884728943c28a7887fb17ec00d41cba03a072c3924379a1aa0174106424d8b42093212cc4f304b215fc1bc41a58e2a16140aa81a486f3199c3d242438ff23fea09ac307066204d20e2c0a3203a174c2ac831f0ea60cfc8ab81570fee09e484681c50cb646a435d80dc8397028c33190d5203a0d343aa86b70d7e0b9418081cb221e090a123c23d1585090e3698fc882af0c843aa86e1205a14e431986f8821f174c123400d85a6061c48d800d007e043c12141498a8615145c8400b801605240ab8a1b06f21e2c7438a4a87c70c1c1828ab486f3178c2aa8e6904570ff45a5415782ae0524522822b04fe1e1c525422b8292291a0abc00b11160cf40a48a4b0f0629242d48a46829305240ab83790016108c21a8b991d0e10d4211822b0f162e6a1bcc1570292002c44583790ef1055e0a4860910c105260ab83e303020ed40a4418183021e4c46d418194f61e2c512414982920604390c79314ed0f8e0ab801502860f8c13f84590e421e1c3128f412092) (ReplayFast.packedGroup 6 0x5bc07b88850f420a0c09781b309d2457489d83631f463f22094c12904b20cfc18c814311e626ba12cc1350252267c51588d9228e289a094c13504d2096412d86ed0016151428f811b111210bc13182730e9a04a48a7902d137e27144e1861f01120f4c78b41298cba02b45238a6914be0f4c094820708aa1ea41714273911228ac8bb89ce84b3222412c878304e624541298a2884b322241398259122909ce192864904e644942eb4269826a096c1318a53229e40b430f8253045a26ea131c91104a6060212dc91504b2094c46c425984a628aa116c22f0459095e52b878314a9094e19f835084931314531424386da0dac1ad4157864a0d3437081570ece028c14b88ce81db0bd4076423b8f261e4453c42358a8611a2118c42f162d04d6118813508da1e2c57e8a7e846304d446b422d8376113210ac705042905c628a8841103504d63c98791069e04d44fd89e314f20c943708181205a3b1c1a6829702ae187c4d68a451206272209ac34f0ab61e2c09a817111ca28020b8c2f5228e453c139902d13d2273c4d98269149504d63c5855b13fe279c45f8a81066208cc0b8834d0146455c5918a550ca608b45248135037608c2116ca55085e0d3c2ad814b0146194c2c786e50b0215fc0b8854322ae15643aa853d045a08c61bc89cc845b02b4119833103760f9c12d82bd07a21e8407b916084474354452421da11a15fc79d420d9f320dac3bf42039a3e34741cd8d1083f700e41ba41cba252468207dc0d701f506962e9801a81db03b419280a3034a199c0e541cf861a06ec0e741ef8df20e320f2c82f1ee61aba0e8cdcb0c4e0bc441a41c9869622840e8860f05de079408981c9003507963688f7883a3161c337846e839f19741d941a590fa0fba076c4f304b2402438d81a481c718040b581b681231bf4509408d8ede00a632d8a7680470c9416140138026051c0464013811a024401187b1002622340148a1b145228ac3a58527144e154c0a2899f143a046c044915f07a6153421387d50fb6206445e88cb1076114c87e861f001a280c0718653152d038e19b854d082e387c3b9837b024e1bdc26e84b6805322343d8802901da2922014c0290f0a1ec452a842707a6051407189b0805322343d88a8114ae149c1e98427028a26cc04482991d7d004e046809100461ec40098a1b1492291c076858f0c76039c0144013811a024401187b1002627545148a27143a073c515812910861f148af886a839f2754056814501460ed44cf8653024e0c5c2a4820681cb1b240f74013811a02440098022815705144d940138f62004c0e780130f621e14119876f14aa08ec2a680ad0cba0b8410385a0802707943d880ab13d2279c0a280290616111c00940ab83ca1ec40e8830b046605140098421088e00a44d9852314ad00a630386c70b1e017431d816b03ee00a40d840138a4e459c14080130c3e18ec05580e50b1e215c04484248027181c8b3892d0c3e18ec00941e583ca27920fcc0ad049107960a28233135e022475f8fd514a50746119814513621f3c52a41cf8f0a279a072c58f136502ae30382d9041a087485f40138a4e1b1c16983e90e821d1c36284c309ba138c3b18a6d0026298a029c58521c1008e046809101ca02ac50d89bf0472223452581cf028a268c050808700461e1452480530b21073e52380ab815626ec0458145133e14a486687db10762874083c3d3084e0f82073c44701cd02ae44681cf015607444e740ab839e02ac0a2808b111a008c30f81e50f0a26c40838a5483cb2a044d98a57219a076487f41cf8156073c0a285e3132e14a475f87db1076008c10189c0839f08e405581cf028a178c05088550046187c029899b13e6041e2948bb92199008e8b38023152d014e1a485530c0e0ccc2988637020e05541fd818b225636244c2822300a61dc41788d8d0e5e1da2083c61f060e1b446c581071a96098c130908f03c9041e42a80fd1146041a0e7c0ab10aa22340a288570f8a208c0068a170bfe073a055c0ab111a06e653f878514f902ae4e580ab0a6207e419981450bc626bc38982390fb61f5c41d82bd0372187c7a482ef064a20fc08b8ff2837314a487e8a528157272c09381f9028a26bc38982390faa1f7c45e80aa830f1b640aa40ab8236152c3a680ab13fa1bb452f845521a2294a055c3330fae0af41a4874d04aa08d441f81b9030e095c05541f9911a29fa0e8c7851399059e129838881cb0234048816701ca286c52581f901ca26fc50d89d902ce292c17d81451346021c08d874d045a0c1c0dd8a3d015a197470c83e70ffa1fec52387f110aa07444f841f98f0a2922072c16701ca27544da89e90e9a0ccc891808b0f0a279c0a281f913321f6c3ef811b0a521f5c41d89e510aa274415f89d313b60f4c2a6842721fa140c282861f014a15f4313812708aa2772072c16701ca28ac4dd88b7143903960b381fb01ca1e1418a8a5683f70514118814502ce06ec116823b045a06ec1988167048621540fd874d116e269411a89f283f7295c0fd88568487191453f423b95022ed452a416782ce286c4df89d9066206ec116823b0146051451e865306be268a11dc9bf1492090c4d180870146008c11d8a4684872bf4524416782ce149c12189b50c52022c0a281f90fb620ec87e89da8487059c12189bb062a2872121c167028a)) (q (ReplayFast.packedGroup 6 0x2c525861f024e092421b808b0a8607ac07941bf837608bc186815901d2024405381711de20be46598b450016286c30f8f6f22ca10dc04581e682e30244053824282b3024403840e9814e08a4048c159012203a4158829505ca14243628999056a2772074c1430122056405380e902e2413c0058999136a27a44ec89dd13be151c182417193ca02460ac809105620a5417286c50ae60c4c284409182b203a40a1831f0df6029c050800b22e60b6c4d78a4702360c3c2f1864d0faa272c391822f03762fa46c682c1012228320acc0a711e2050c05380e9067e0c1c17d89150c9a25343ed830b0f8607cc12b40e98286029c8d282fb234a0564235850902e2078c8d282070fb61fcc05380e9234a081c3ea830f02360cfc16d88f305de2d3c053830b150206fc47b4159814e469417d8159234a078e47780a713d105660b88573234a029c10387db0fe6083c074c74d06720c2c16d830f0a3e08bc0dd8087045a078c074861f02b2420c7d485b7046b466c838420f8a3e469410387c510ea0624053830b111208b430f8fa916e1081e28f80a71dfa0c2a0dfc1bb0e960b020c4c543087613242af4171a34a055e0538914829b0be48d2814a815309e406c81c90565029e05480a711d1044e15680dc8153029c0b8812e814f02a408680a9014e2bec05180a90ab21ba40538113028609fc2ad846b0a86055c287843f1362273452a814d026a29241b5916282af05c4054814304fe11ac53c85430146156437480a70226180443789ad13920adc09a8a5d09860b8c16d8748814f02a48ab834102e20954053831f02ad05f6262813482af028c80e85590eaa443430d80dd09f606fa053c0a30ca602a48ab814302e2156c0be850f142a279c0ab80a7139905f650889e302ae029c4e4415b9e0e15da0a7c1bb0ca102a60b880a90ab623942a040d5955e1e4c54c40a98ab2050c0b881890fa62254430800b135e452c11a80a9026a14244e240a98a86106443a8dff14bd029e19a8241061e046c7808087037608bc3ea87db05821fe43f984ff0e9e1d44134820f03c6029405380a9029e05f47e4815b020603520c4c18902e30b0c0b890d522ae01742c785fb0ab21ba40518663203a174c16d82df232206d448382fd07960c420b8d0d513ca096416180a30ca6050c4d7830f0a3e14242a18a53015a081c0b88a4706b228da12cd0d513ca0b0c0a1825886231d1c3a485b30ac10b0e47482c2860b131421b813485870b0c2ad83b521aa163c8ab901d0146052c23586f70ca60c142358a2906221d2c4ea8a1d14060cd42178241069e286c10989bb013305ac04c4213815a06ec117850104250d3e28e854307021ea443c8515099245941b38a18860b1e44182854314aa256450a89e7065e0afc11980ad06a60cec410834f083905c62648170869f12343d7406d860a01b21a1ca5d0f0e298a191c2fb11d6095c19182888653190c318879e864710a425f4319812a27ea18ac9fb0f1a27fa15bc6c9056b13140eb418d856a0adc177818d0c1d0c4e243914b135e075c52f430b939e1e0c4e64205950208144e743078d22292a17ec6ad0d62198c1fe42fb93621e0c4d942298452289a072c45501c90bd627e841685af0bf416b4265861e0992111c2230a8108de33d823685d70c7c78a4033a34a00ca126c3bd11e9009e013824c830b167c001416182c244fc0ef818482c339d40b08ea885c7164c05142e19c763b9c2468ed285af028c88686130c4d073e08d81ce837f403c0df405b80b63d7a16ac4710cbd09261248a6c8587235c51342b38f26286c4dd899f0a162872150c3132316468a09ac1350831090e46c82a0812b025412a80f706920d44121914711b204bc86a82a195021e4451542998cbe1ac20a4c547029109de0e087e70c5e0d0a0b6c18b0bee06d20aec3991da903c60b69158812b095407b815d21aa02543768914812b095407b815d21aa08a45138277012a095407b815d21aa024424387232296156c2758eab04aa03dc0ae90d5048603c40a18a2704721b02121c25501ee156c14c814a8123024453f423b9c661244764415d84aa03dc14c823a812b29a404a815d0016469412a80f721aa24520aec15d001629a20aec095054211ac3e9815c823f115c29a811f07ae090a150c2a104aa03dc1a48708854302543e9891082d305a425c429986320b520e3c1c71f59025612a80f70ab6049c005814b00ff0d243428095019201fc457428994c21e0c53142838b0615fc39442818c1606da11dc721144d04be11d812e84d308bc7fd42539b9a006a09acf451e0103de07b813513a2094c4f2413581ee04d44ea40f7850203dc09a826913da04344fe4281826a03dc14089b7133622244f94281828627b2134c26901ee27f2134c0f704d209ca118c43f046109ce500878713f509a609a80f713da0cfc4a6813501ee27b4134904f234a002c4f88143153627dc4db899b13ea10dc2a18efd098a14fa0bbc1af120e05da134c13501ee27b40a1826904e622245478783151909ce55b8783157109a658d87831631098e4ff87831401096e26f86da82af26b43c689b081ef055c07b425994a6272c44489ae82af0c648ba412983f229e207bc135144e04a409a80f702ae04be514878d144903de2ad915702960174191858f0dca17ec2c0857f22ae0ed42ac82d9172e) (ReplayFast.packedGroup 6 0x3e0446380e71e6104ce0cf82c2820f0d9429790b50cbe227c14240c9854a06840cf8081079e052425584b100c201bc7ae810706ca42d408882850192071a083c133033e04dc0a5806b10f60b6c0f681570462020c0ba864d0a52076408341338342067c0408149079e12ac258813710f600d40999021050902060cf81a1040a020206ec375059e0dca040c1810292155c173406f833e05240d080810bba176c0ae8557096e141c2ab856f0301002e152805d033e05242aa81a10696002c1e784b50ef5002e0d08149056e037416c806f026e066412a800b111a0b9410b8b77145a10c434042e5828a1554786856f0a5e028443d42b787260816821815c80df052409b834b00de16b43cf901c81bb05241028555054a0d0488d875506ae38943bd838f042e0372102c149054a0ed416e41498f96067c0a4820500e60b947e3420583420a9403081990d5e44b448641498342067c1e782b705d60b8c0a482db04090bae2a982e78ade0b9629780128293052417142b78342067c0ae412f86921b0c097405f80be1032102c2b704090b8e0398191029b0534009429d80da0b9c19d42979182202414e42959ba604dc71342039f6621ea089c113060105262dc814882bb080c14a815d052e344a16fcf6b07190b466de8e56854f06c40db82a71fc90b268388e4c83eb17cc0fa40f181e23c3a161c13710f5080622e8557050a006410084c08583190c4a042b78f0a052215ac54f09ba260a159cbaf013e2e82158ca270f1e29f2156c99f1e3228a214bc295072e349a14ac20302ba0e841ca8d1482bb0e941d1815c8407080c68e83a7073a3b2a144c3b91fc509161cc824484cb215426e853108ae1d120e9c38907aa17542ef41bd857e09041328525037a074c03640ff88ae117c07f427f8a621c7a09ac6fd0269048e27384411305033e0678f05024509e622286b084e71104009426980d607ca131c5a70b5a1ac212dc79f0cc6028a12cc3c71f79095e3af83888017002c4584249801617aa123c00b138d090e00589e08463002c5c3422d80161332115c00b09a108a600584d2841f002c52d42078016288a102c00b167907ce00589f883db002c58e41eb801629920f3c00b141d078e0058a74838b002c4d54191801629ca0c4c00b14e106060058a3282fb002c56b417580162ab20b8c00b149d055e0058b9482a3002c580414980162dd209ac5490ee6230c46287a70f520bd4249412f87f60bdc113411f8eae1d6400d40138016004a07bc00b064e004a074c0e901e70d2c80d40e98e163902053c0a7048e2d9206cc3f91ea1035667a8e8b018635f205dc0bb017e031c66840a9815203543c78785177903565b2878116d902a65dd8bc10f122daa053c23f04722b6a035c00b00d502563c28ba280d30e4c034409180160642039c00b00e5022e2d981b280e3195450e40338ab21d543b583d9023d005611f82391391002e038800b030200543c9807100660c6200ac01515fa022a00ac09501160054038800b00662c3c05480f6811701c4005812e802b01c400580330ab6150404580d5064a1bb407b80a3052e19b4337822b02a202243b3861f014e41240ab8091002a44da053c00b16a501c604a80710066029c3c58a00814f00cc00589ec8123002c561408b963e1e4c588400b812a002c01982730016029c04881c50115029e00580a7006609ca053c0910116413c005803304fe029c06c8231136e27d44fb817d1335029e01980f68123002c0198314801702540388091234a00cc045904f001627c407b89f5029227dc21b8175028613144db81351335024604a80710066098a045c03313f901c601990d501ed00ce05380330302050c038808b063e2b042b98033014e024407480f302e208b430f91a910261b1400582b503d905c601980a707bd03ce01980a708b103a6038808b209e00cc0538342812300cc05389ad0f0e26ca045c033014e1792038c033014e2442019c0a7012203a40198071045205d40794071806603a4053807105f232cc30f82291de2002c0b8878b14ae292c124808a82e3002c50e8a1b22ca022e045815680e300cc03841578a363ebc2418514806703a404882eb05b6050c05380e9234a291c28d8437001605240488033135e19343e288750abe272c8a585371a66187c8248a5281d3029c12180e90122029c19e815715820b6c4a6831d02e2079c235814903122a9c05381e3098a157c43a87c5040e0bea0f3c25b001505c6048815715820c74074817083c7029c1444171814e05c42a28256837f0b4438c8dce831310bc12b4171814e0c8a074c0a7048603a4048831d1582055a074c0a701d2090c2b9815681d3029c12180e908d6055c048800b02b3136416d86070e921d1c7a786e30c3a0fec35440e9814e150c074830715420bec1858915086e193408d81350faa1f7c26488cb11d6181412b820520920f4c3a6861f0a061aa4244840881d303a405382fa81d3147c10387c510ea06241b080a711d502460748509014e02443c5817105ca18fc16486c5196614dc4d982b514c502460748509012205c4172863f05921b146598537133e0ad450f40e9814e05643c580e913d101b615f806c82fb150c0be415981d202444ea40e98122029c07480f393761e2c4e740e982b203a404880a7045e06ec0df878b02e23bc417c8cb30d96)))) (q (q (q (ReplayFast.packedGroup 6 0x62212cc25902a2339c81e8e5d20ee37ec727828704c207ca12cc1510356339a0a8c25902a2000c1e4825f0e6e411a12fc25904d2397412c90771bf60984727873d0311096612c815182a239441e181dc84a71ee4034415182a2094c0014257800e0dda0a8c56d02a1094e3be8e1d076e0eec12881a11c86095c72f80170fd6404c14d8ce704a636fc83b88e311f237ea12cc56d0005094682181ac82a30eec12c8dbf02a2094212cc5cf076e0a2a128c2510005095e1db901084a706ac128c0bd19cd054603983b70b9e0ec43518e5b1b7e40448218e5f04ae390c112877104160542125c1c702ce395a03bd12700ee101a122c061116508d63a48747034a1aba118c4e70c9d069635b81a4825b174c096410f821e3d92115c48f1ab508a6246859d05723942111c3930bcd08661c9822a842f0e4c114420d87260e0a102c39306fd080e1c9857080c310ac0304201887a01820ffc3a300c107be263806083db0e7c03041e5873a01820efc39b00c107761cc806083b30e5c03041d3872a01820e3c3a700c106d61d2806083370e8403041998d160b420c7cef104c9037e25680de830b169c12c418184fe01aa011c02300d505d642a806a82d3047c32541678b4e07ea0afc127209e11aa026c127009a11aa0aec41f09f2106a0abc0a100e505367458e8f0d1e3a320a4cf49125e1d92090c1271a6611aa03ac075091a122c71741159c5201d42478e9c81f3206c03040d5895612c432f40bb802a2892057c0d50176455204dc5cb0a6216942b184e10c1a1a7c3b280f908e640c2048cf13071900ee01d8f77021201fe1f5876a80af16b47df402d86fa0182015c1210a5608d4015817700ae066c85e825e805708d4015825f1aa61d740168eb51aa900ae01590bc80db143422d913c80870d247b582df02ce0a2c8b84019880a006200ec639003a054a00cc01916c2018200ec11f221100661a48393008602c400c8189111a11140a382dd04ee024400e838b0e4613b40a2824b00da054c7fb820c80db19a42f98824803b062400c8445028e0d2416e82770aa6010c058839300fe079404d81ab034e17f42f9811f1fee045400e806d015e04be0c7812f1aca07746cd412f83b6077c73340af88562702036cd111d2203046ca401d8312154c00c8445028e0d2404d85f30bfa047c02182dd0122135403f8393022a0ddc00e82771fee069c0d081ab04aa07fc0368003015e06140af87e10cee11f473e80c11ae9045630a8152815f33c467c8cc508fa076c2d787e880db00640c48445028e0d2404d839300860b748a880b103ca09dc0d081ab090e0e640a3888d03fe04dc01b806d08fa17243f6883308560e12036c06d19d9026e1a48393008602c40c48019028e0b7404d821f043209b486181b08137062422286ae8123263c0c440198032010c05283490312051c41f827722a205145298a2714fa272c4d7842b04723c7a00cc019008602c40a6406d80da29fc3c28a2680db28a411c8adc8033026c021813f012205140368019029101b6058839303c9006603680c7017631d400c406d979a34240628cc1003302bc0588393069200d485a8ff700321bcc22f845b08c201b42d3804a8123435404840bb818e03046c8409181360e4c02180bb0292045439180911d86031c6874115808602c404d813f072602ec03685a7026e02bc08a85d1023e05a483b84f108ae0db485a865f0402083208ac5a700d60d242f981ad02d22cfc7c490771e7209441fd40bb81623dcc82181b4813711140c4406d8bf209140368eb68087010c0a381888087010c1c983490176062441f8277013502ee0218393069202ec16e827700d6026e2a98445028a050436981190136080a05dc0430726059c1a481150aa611140a0879d01750456171875b0445010e1a48557230e062422286c3022a0e4c0f7815710f6010c2fe812f023e117485a41578692461c08a814d8726430a05cc0b9121e02fc0628d3a81733a2c6be80b9052902ee05d8148808711140ae8043093e0a620a4ce8b19ea0e64744413b879e05740304133829a01ca03cc49909ee125a037d111036501b61d283991d71018603081470301018650c813314760184037813a80c328dc0c0806d028a0182036c181146e21543638a0500f224fc198813b047e004c4f7864900da0afc12089bd1046317462f87ba80f301e44eb413b946e004c0a48a350af6060203cc133147606044468a37027601e20a4c133147504ee0e48012826704cc3c28a38826704cc3c48a348267028451b41118a0e3fba050c0a1020f18f400940a19966028400991a5020e1a9c222814a820f17bc2fd80a10262449436882f104a503260e281f301d6083a050c75b05c60284298881701921a7c39b86108193032409880128193028436886dd0e761ec442a892d0d623f3c0bb40a18eb60b8c2228012810332cc8d48611029501e651a806f8f1e28e2030c7550a6201340d4885500c207fc03786090026111456583b501460b5c88681d3024e227407e86130c321fd409d861080df013450c40618352275c44681c90895002e005814903420a94030806f1eba020403c82ff0eb2047c2d68369022211fc3588670813b119c013407981920a940d0819f01020f3c0a484ab096201bc0308f5d001637140a28107026600d40508fdd013a3d5c03c85170a5a) (ReplayFast.packedGroup 6 0x38aa02dc07310f620bc3564055845a005c3db886480a3013c2e780d7101a0152027c06300d2079478e8cbf009e1a9446a906707ee014402d857901263414245845103fa2e0c0448aa880a3079403188d50d4a1ccc682848b00e607f40af404f80d207940318f1d197e013c67f81f703c2014439c80d51a0501460f28f1d197e07842d38ffd1a02170407d8f3715b6183468285d1091633b40b180510fc219dc7db915b030503ee0be8f1d01f632fa034c0630b4e3c746bf80690e6615e479b81f7025e05f407dc445028a3c0a034c06901af0fdc00940699e3a07dc74b812f00d21ce474d80d58eba1ce430380730c222732034ce9d1ffa05f474c85df0ee22b7a031c06319f20794748406383a607fc67b4055851621ea027c04f00c606dc0278ce700aa39540348e5f049239441d680551caa013c67380691cbe0924728806304a101a6031804f19ce015472a81ad00d237ec06b80d50495035e02780630502035c00984410311035e1d680551caa011470e81891ca212340888a6880d3013c03181ad19ce011470e804100aa3954010801301aa0a04301818900d211043da8f6d042e05e42338e5c81ab013c67380551caa202c0ff81e5000639441fa83eb09520192031c04f19ce015472a80631ca203540e381ff1cae000c78e83b11ac602d46df40d580c639441d6804f19ce03546fd802100c639440228e1d0082015472a8e570752000c06b859d00d21ed48138f6d111e085c10184670d1e066472e812d1cb1035e0278ce701aa37ec01080451c3a010402a8e550432094c43240d580c639440278ce700aa395406a8e57038e0ea402780631ca2035400180d71cae01542ec8ce71caa071c00980fb0432121c0278ce7017a407c6df40fb809e339c02a8e55038e011470e804110ca218c3dc888f00d2080c00f868f1ac6101472c40d781ae11940278ce701aa03ec72e827b01fa04ac0d740fb809e339c02a8e551cae071c0228e1d0b3a0864431888f1cbe16ec2cc85e881af013c67380551caa035472b81c700c6394410b8863111e0ea4001804f19ce015472a8e571c8a071a06ac0631ca2015472a804f19ce011470e880b01aa07fc12580030b4e23fc01c83eb1cba39b41bb8e4308ca11dc2578e5f0b3a1ad42e3829b045a22ac37f40d580c60eb47284063809e339c0228e1d0082015472a81e5091a092400982191cbe217c7db820d0b7a395c399818914d2153c3274045808a395c0278ce700aa3954031804f19ce011472b83bf000602f40ce406383ca39ac72840458026018c44780d70089018e07d804f19ce015472a81c700260d842f0880b0bd2080c2cc85971cba396465a83f701aa0fc420080030902018c0cc40fb809e339c02a8e55038e17842de85bf1ca2390c1d4800b036d035e0278ce700aa39540e383610042007c07f8dfa808b218c8138013009e339c02a8e55038e035c721821900d2121c3e580451ca1035e0278ce700aa39540e383611b6a37ec06b80fb1f2604ac0358441058503fe8368d62809f067c1d78e51078e395c2de813900aa39540278e1d0432217c7db8150809f067c1d78e51078e04e402780fe82a304e40a88003033e0814208819d826e36fa09cc19f02720ebc728413982a2121c09c8055033a39520a8c19f04e6004c0a8819f80aa39546228e5103be395c0e980030d9e067c222825e833f015472a8c451ca2067c0e9844e833f015472a8c451ca2077c72b86cf030a14d40e9800307d60f044058223033e0482111c54f0ed5067e0178259090e01541148e54833b123409b8e1c82f31adc3958219042e121c23285ed03521bba088c111033903fe02a8e551cae16f410c86b30419015602a83bd01fd0546221807281ff054472b80030d2a0934673800304d2015407f83ab1ca103fe13b8d6302f2390c1268ce7033e015407f84e10006054472b85bd008a09d472c8597044636cc44382651cb509de1268ce70186000a132c21f071e3edc15382a5041a444c72f412d8c2604b20bcc24d02a205e40d8424d878a01520cfc055078a05440db40ff80aa05441e281b700aa0f146738151000603fc2728073049a1ac207fc055078a339c1d58e51008a054472b85bd033e121c10688312026099413b81b1043e0e3c153828d054a0b2c70e90511bf600e407f8557098109de673800304d302f46df426580aa0f14673815109ae000c03986ab049b09d40d7c0c31ac5067e02a83c5075605446b3801280ab01540a881b102a2395c02a8ce703da410c7284055835e393c02a819f1c85015602a81971c390156132826902a2395c81e83c11cba396412684f10cc2159c2228054849b40f472e8269049a121c40584d504ee397c25088ed089109de0a88e5704db16fc14d86b504d90996126848702a2395c2df81af1c9e1cd439d8e5f1cba1ad40cb826484db1bfc45687b7002d0936017824d04b101563b28054849b054472b82891ca240f472e85bf04d206bc727824d1c421fac43490691cbe1cd46e1424d805e09a40d78e4f10160a3414d8e5f0e6a447c39184ef0aa20932134c1af1c9e054472b800303b2394481e819f102239747218e5f0d6a0a240a88e570b7e121c25282659c3a005c14d90c0835f0af40a8802f11fa06ba12ccfb31c3905460a88ce7079a09641328185005e135484b813884cb15b412c425f8c0e)) (q (ReplayFast.packedGroup 6 0xc43248559069a0ed43aa852f0d8e0c9c05181452036194c02686f70e021c1c0a3863500423f240818037221a4294818845300de037c210846500da00f402280051e361b9c37b820904de020c022805d007e1e3c4cf89d503f2287201fca5513ce02b401f405d935a294409489e2808b08dc4268a24800b00145148a15067627fa002c04500ba0cec4ea800514390176504800513a501164f989d1000b02b400240378af6004a010c01300620e441da80a300260c9c72981370d8e0174485803709f602941a6901b00621c040a386f7009a194c0a2852f0c92156488690a52062114c0378ce10842119401f80ab000b1524016815d1086211442588cb0f8a200c3d387ad0f8e200444c849b092600144d68a1113c62894184884d065e102a002c2370f1e23744cf8a0313aa0ab418b8eff019a04141088021010a071c002855d05221a743e687e10eba03bc0b18266807f28a450a89b114f229544f3832f047e0c242a4802d02ba211442587a70f5a2004205849a8063004c0188247008a072401f812c808b00c41238013139a01144e481470f1e26ea01fc34d2036028c2978559076a072405086d7221a13ec670903080630d341da8013007e0c9c051901b0062017c3ba8fc8806300c401f83b500260134193852f0ab21d5403b844507f20fac28b8147028a024c06589b114aa021c0168d7e81970d3480d8701064e0ed436b88a1009501de01f80130a5e3f1c261855911520514018834d20361c0437b83b5009a028c193842d0026228453089b108aa436c52a87d50a9200b48984031807e004c193852f019603a430080771f8e00c41b785b5222206da03bc03f01e20ed40518013064e032c72980e90eb601141fc85b106de16d4888856d028e024c03b90aa81e3032c2d680e881971b1c0a280130eb601141a6901b0e0e028c29785590eaa19cc852821d028e186c818809300860ed40518013064e394c1a6901b0e02013402586e7012e00b4055ca1d0f1e294204bce9b0eba3a5a03bc16103ca04ba037c8a9009501161a6901b0e0e1c0405183270d8e14bc2ac8755111a11140a390df0b1e198c0a9814500ba01dc01884b30e5a010c078816f00dd010e1968112807f004c035815703e60644186874b00e6455c051858f21aa079c0b8865304860cd4120821306c6018200aca7f008a00fc05281e30aa6010c515801301562a040508145024619244d982d3012e273c00a88b30a4a298c27182150c4e1b7c3a1870f058102ae0558a0114fe078c2a980431456004c3c78a7b11ce437c1ae814514da130c53180e5136502ae53f8045068a00fc0f18553008628ac0098175059a2a043c78a7b21be04dc44084850e6209e204bc06114ad01160558a7b012e01145404097827226cc0558a7b007e03ec52b8043145602940f1855300261d6c29580cb1402025c4e780bb046208e412240cb827226cc0558a7b008628ac50b81e30aa6004c3d18a7f06ba298a055c1e30156010c5158435008628ac184823f142e0cbc06583530bfe05d453f40cb808628ac01f8a57086208fc0528013104e1f0c06580870c92273a07dca17007e02940218a2b13d203ec0958a7b040204e44d98179139e010c07f8a2a82f3046c119808721a6032c27a87ab051d04e60a281e28257078c055804515021d2c4f48a17007e02940218a2b03c6004c08d8a7f0722273c87a8f0b051d03ee0f18553002603ec4418a7e81f729ec0f180130882010c51589e90466295c0c9867508623a9201fc0fb007e29ea07dc1e30aa6010c5158013008a2a043a580fb028a26cc08d813902820d141a48a1713d20e444e790f51e1604ac147413983c6004c07d88e70272040c81b801303c603ec222814513660114540855321be130c1ae8a6311ce29b40728a0108aa04e452b80610a9200b424a8de110b202b43e289e921ea025c4e740fb808a03ea09cc04503c6004c2a9888301f500fe0218a2b03c61e3c540803f14fd04ae0568a5681ff004c324843481f7010c05d4045814229fa021c14703c500fe07d85530692050400988a101d2048c0a28649028e0284049853b02ea1d4c07f8f3303a205e430888130d8a0bc4095803f00863f3c09c83d7206212047e582b5167e0fe41bb804502c204bc01781e5197e078467f4179914203a405080ff1e66192429d81751ec641bc2fb812b02ee41741fb856e81f7004c2a981450c92051c050809302ea04b433a819301f6057e44b88a881f703f470387250f1203ec5004151810e267a09cc9b71376265c4e184a7137104b62a9853b0142028c80e86d7221a3f2406f903082570bb484240ff844a062c30782ed1ed103ee53180eb1365035e20784111bbd03563188610817f110c00940bb8372289a049c0bb002a08f44dd407f80fe02fc044c2e10476123c2458e3080ff01fc044848f0922378a044cdb91b6d01fe6f28df1091a36ea034cd9f198a071c6d0405b9dfe09c43ea861f117a452454b4055830e0602028c0530cc60d1a027c04f0b8a013c2e7838d000e45ec02790431cd6016c1d8805100fe01a478e84bb08ca121c0fb8055048e02d46ec40559ae2363402a8d5880d3013c02d84af0b4e0a4c034407f9cd62f2c82084af00d301fc0e6405b80a2013c2d3829300d2016c01a840306ee0dd422b83f3215d01a62e2804e80b7016c04f854f0f2a) (ReplayFast.packedGroup 6 0x174821800119e6010424381510a2e12ac2ba8ce4804f16c416283750012001c4c986650315003e0128d29033634845eb8027000212bc02e85d907aa003c1c6800701b9017604183eb0155009e0128d29033634845eb86b5004e020c1f5904319e6010424381510a2e12ac1368ce48083048481b848f19c9009e5eb8f7719d60a7c232802719ba264c0a8800e804b01040a7829f0082053c0848ceb0b36129467284a3000212740a28151090e2f5c85a8ccb2086009467980170fd21f8c0b2825504da34c483080908083019467980cb037234840a586a119aa42848088e5319ca0004697829b0416104c595807715e9003e02e8f9c800706d40e380031dc6003c4c986a107f237bc05a8da8801f071c0da80031dc632840a88041027e115c28b83eb001e118a020c29f20863a0c06c8da902a2121c650808307d6145c25484ab000238f414d80170fd6404c82880b51c2a37bc01c80f30515000e0da80cb0376121c0a784a3094a04240008e3700061ffc82180410b363a0414d80170fd21fac3f1901302ca414408582551c26034423d41bb8196019474081b902961a8485090111ca637ac71b80011dde082c14d89e500ee284a0dcc38b071215fc12b409981323362078c0f11a3606d4769418183023bb40e38d248303066c0ff8d2c819307b40ec8cd880c7018c0644095812a06020cec09f0b8900f601e819c836f06ec0db81b8837b0e3c10f91570ce906ee0dd81b71d5906ee0db86891df106e634b86831d6106de33f86930d1a3aba0d7c5cb201900f60d781e5007906be67b81df19f906a63a984750ec902a607180a8833f04347a4419d9d4e33ec0f68e928333064c04f8992832738ac1b8866106e615fc859813a832305440418122831f37a40e38cd2831b403407488728317054423a400d9e9600320c4c23100190446088800c80a3014400640d581aa00320c3c2230019060e473800c8137026c00640dd81ba00320c0c2b3001905f6454800c82f7063c006417984f2003207bc0f7001905c64c1800c81cf039c006416f8e4e00320b6cfc7001905ae451800c81a7034c00641638d3200320b0c1fd0019057e0d4800c808f011c006415da1be00320accdf50019055e463800c82a3153c006414f89aa00320a5c4e30019051e270800c828b1374006414389b6003209fc52d001904e6273800c82671544006412f8aa60032096c147001904ae222800c8253110400641238ade003208ac56b0019044e2b4800c821f1594006410d8a620032041c52f0019014e00680130cf6008404186430c62014c00a41058ac60032010c423000a008204fc09f001903fe006867b0106108c3c484dd09c605d45108a1d0e4a171407e802d1c1d03ee00280e281f30b543de40f583e20032079c57f06ed03c60ec81ed1a4903961b08012819715b4006406380c633ec0ee8e92819333e474f81c700c61714750406b817e086a01ec1c71d290036065800d0ae60622006c06b0196050c0e28247010e039417183170236079c01e81e3066e1d2c0f9824101e2003410780c90d9205ec07a87d50fb22054402807383aa09aa006c07301ca0b8c01e818903ce07cc12080cb02860714123852b062e00340f183370e96004c0a78159048503c60658143038a22e417140e98b4e3cda071c0e90b4e0d2c79b80e30eed03be496823481d3169c3b64023869a008a072c0cb031206fc01540e38b96429430640cd828a050c065c133040e064401e8785002901d603a811481630fac01c847722f502ae25483d480bb07ec23b800f8afe0174007838c8133336c0ec8cd6810b34a40ee8ed681071e24513407787aa394c81b8f2c80df3b5c2338e0c80db01b403781df03da34a2037cd17038e3b5a036cd2b1de6079476c405d8b020dac1ed405b821e1dea026c1690d721d02022c0bf224100fe0a889ba806f1dbc0028a7c8057051c006c073001a079c01b824702e207ac01582430312001419f814306a207140e781f2805700340f3803f032200dc12381eb02e21524009833d031200141a8876f066e1bf40f98241028607140438ac105b6181c17890f500b61f543e287df0d8a1b2445e829711761d243a0820f1c3e098427282830a6a194c01586af152e089c0b683ed027e18b40b4400d807e064401b817100e60114121800d0311011612381bb045e02b4174807300260714043852b11660a84030861f1f52062201fc013234a01ca01bc1eb02e200dc01ec76f000a062201bc0730636004c0f181891b9e0f740f380371582090a01bc65d015a387c42380f8806300c40398553006e2894009874d066600f450884230c9229dc4e48175028a27ec4d681bd02be297201ec34500e6154c01b8013084619240a28a77012626b409188a1007a299c01f80d507d201cc5288a67005a05d44fd82d3135a004c0c690370e86138c52e80fd01d6380201fc17513f61b1436f8a5d03de075a01ec2d3068a045c388818c806f051c0394031800a29da010c2b114ed002e4ce8a0b142a03944f54005802a00c4009800500421b1c19380a301d2191c300800b071e02c401b82c9222100de47d80308017001407980e9002600c432383270d8e07041a683b51f920464888816b0442038c0fb873507f2002a010c015000a4354039400580620014010810d002600c42c780990295008603980058026))) (q (q (ReplayFast.packedGroup 6 0x4a01aca53006a002c02d805d009a064a02eca5300b604bc0be405b8256004a028c1990275012631c8012808b104c6ed4043881e10546ee401b81ce16b4099816b203a006c06f80e70146198c3aa80510f3e046484e401b81ce028c3338663069a4074022805d026605ac86a87550282188c021801b0d7a4272021c0a30d3e0d3480e80cd21aa04cc3aa86370c760cb403d830100860a8c1558176808b0114073803501da033402e861f21aa00dc4e589af144e45044f240458266039c01a901d0146199c331804502860d34320832107fe016c35e81c300910176009802b0286034a024c1330eaa0f6c02e404581a6004a01ac0f701ca00d430280a1001602fc0098363008a0b4c0d1404580160b340774035810a01c401a80450506181400580bf0a3244a404840458c0a002c05f8163009244a402291a1125a0e1a022c00b014211ac05f806b080a011403f805f011201d40628099013a05fc6cb409d891608aa04ccd5f1b5612346ce407f90f60ebc03f4049817e146201ac0710c0a002c05f8137006a04bc0ae817d0092058c36181ca80930a0c0544035826e181400580bf008200d47a988a704c6055a01ac0bf02c6027c0c185b10092468401a887a80e3181400580bf00e2026404e813a81530464048409d8c0a02fc48f80448133058c2d880bf001600bc048c157011f04bc091407f80fe01d2038c071010b060c0094071a0ae0112034c069109e023c0c7848f016a338a037c06f00e236540f28cc480e307fc0e98cc280df367c6cb81dd198d01560418406801b01540064065801605c200fc00b005e3ecc265801f022200aa00fc0130996002c00f804d825e057200fc01f00770804018401f805e002c7d981110016049c044803b0ba6007a01dc00b024e004c041816d005e007c7988f63002f005c1bb401f8016007c7678ee5091a38e200fc031000a195403b8a1c802f189c010400b829604e400b873d019600ec02680a10e6a0514002806f003e11ac37e803b0142005c0a584c305b20b4c066800a80af04bc0a0404d80ae1ac201dc01705a605140158005024e00c409c84c3007301dc50e8a03005a018432a83370269005e00980170196052c01c82631f7d00e600b8071019604e40a5810903661ac400b80710226041409c814502961ef400885ad007200ec2c48195009609f432f403b8c5a01340a94017829600ec7df88a1028a005a01dc145007605d400b403b8272052c0a2803b01fa07a400b403b819604e403780710076052c03280cd0e4a01de0028789006101c608281390296042403281450e6e06148bd8009000e03343038077010a0d240a08091000a00c43c4807101fd02460de81ac810b02cc0a082ed023a005a03bc607026e051409c814b22f6046425980cd0e620194002803101b619d407080fe80df05140a58139037101960a2802a80bb044c28b404182a2050c091403b813200ec70581dd1c2100ee04c80c9036a3822013c76f0009007e0788eed1a5a077476d401187e21d82007c10d0b49000e16e871703e9000600880010006003c00f917b006a07740134001801e000400f917b006a00446d180c11d45007e0008011003e07740f28ee3029604fc0a78121005a294a00fc0030002003c0088ecd03fe02146458105003e009e0618d9a803f00d434d82f322f500460008d210026000c0078d1703a602145eb8011006a45ec2388105216900460008d211996031467f400f8002000c0078d171a420764695400f801e06d40ee8ed8801f3ba40f68ecc8003000c00080cb00d900060008115021e004c095800f01c6056480a400f8b4e04ac1f5900d015216240d481488003032c000872b0102169c2e6811f0e66043c00780111d8a3bd470a826100260014012812b005600c401d8781050e27fa008c5a7019600042e6811f021e003c00880030e56020439981e51c1a3aec76e826100de007c012c0130256008200fc10f022a00ac01d9189050e27d2000c0110006007c08a8f1d1b52000409080250979000678e8da91dae00042488e3d004b04dc05a8dee803f000c0088f1d03ca366c0608e968023000c68b80cb00da34a400880250e721ccc6988001003e1ad4084917b19d600e404e8cdc804b000c06580130256020c0368f1d199634a468b80e9000233fc2458121016e063409b8cd4803f04fc000816109160482008c003019601b40088d2f021e004c0958031003e19543c4812d1439007e07d80148023000c065806d0d46112c5eb8003019601b4087800f19ba04547fe86a31e3a0fac008876b0352005e015802080233434665810919d6097401880050f120b1c40787e31fea076c67f400f8162059a001c01300060094007802720863a1402090a1202238fc000829b002e1fa43f587e3202601742438151093a053c82890b50212385c6d68e7710e2007c2ca857f02ca0e3412a801080bb01040658ee90d4202f46f94041a0863a140418ef303fe3ba41f5805d0002010481b8121091e38fa020c5c7090e054428b84ab1c7e0a6c00b87eb202621a482886cd1c2e20ac77d40278026000c01285c51ee6001c8bd818707d6027a012cca90b4e0a4a007c0031a56169c2e7800f21660dd2007c0830b4e2f5c2e28f7302a2001c1bb814f030e0fac091400380062f5c0128d29033634840078d3110563374013808307d6) (ReplayFast.packedGroup 5 0x17f408f80190012044c0018027090e01ec0088007026e0034012815500fa4422012c12f00720224040806910921ae2006c12f007218f409888370111001e2f980030bfa0024013807b090e004400680190072016c2be82dd107e010c34f819f01120bb42c6845d00ae040c0098007017100660978009000600642f9877d00be0a2c0a082ed004a009c2438011224a004a012c01900b6067200cc12f001201ac2ea882f20963f240a083490121004601c805b012a2d5a004c12f0099001e097807b0cf2006408b910280070044232917b000e3dcc00184650022461409b818500b621ea001c12d08ca004471591850006016c1eb862d00a9000e23280111c56000c8a8917b000e00248c2818500b60094059887a804b435400e4003802207d42329185030a38ac01c805b004a068416e8345049e0aec0018027005a01c4037806303de03046894025825e1194008917b0072009441f8345049e05047f98622804b11940089185030a016c057401188ca0044330802f0f7a05e200ec039017500460358465003a004402c401d804a119402c812f004e044c0848761235e0072012c12f00b60092048c05b120902260868148810b002c04d404380b6010a00cc039003100ee005803a80ef00e403b407f821a1bc2036c10d020101a602d86ac80b3016c3584039825e00e2028c479004d013e0058742808f002c3a3403d825e002c2898059023d00ee00b8748804f002c276402582ba014200fc0410025005e00580250076005c00f813a802f009401e82db002e016c01883c1036d005e013805b1e62016c01783c1002d00f602d844b001600ec01283f700da002c01d80250079011685c819700ad00ee16d803b00b60114012800b07120e2c1ea857f000e1cfc1bb86df004100ee0058025008e01140278433206e394c35083d500fe1014042803b00d10216005803500c201a203fc00b0d4e00c401d8ff10cfa060424781c71c69013e005802500a2011e7f180458996002c022802500a2002c0c880458996016c16d804502f60082022d043004a011c0d8403980160132012c0390c0e0b6c0a8802500ca0082012c2db0e72004c012808307ee1d9201cc12f0016004c04181230356069c169860705b600c401c8075009d00e60028039024d010e01a80451d6e010c760404581ae011475e407b84b64072025c75311aa257404083eb009500f602d80310d2600f2025c6b90b62145c23a804a80eb016c04980130c920092014c00b005100b60098071005a00d2020c129008101c609391a508d50106041804080d7016c357405f8b9e04cc00d834d1cd60a2c0a0405d81d206bc883404d82ba)) (q (ReplayFast.packedGroup 4 0xcdc1208019102a011c02785e10d8a01cc34e4019896a12b400c4029802a004c004801700422284096812719660cac318860f0e0617dc023402580ee0052010c12d004100560968021025a049c009801f004a196c020810d002a023a012c649003e007402080290e3a008c012901d01960b7441f832902990056019816e8003000400a4019801603d401e870307ae0062000c001011900b6097804a805300040144027825e0192012c00100b900860008020803f0004018401d8002029a00dc12f02d100660978516802304bc041815f07ee0fac0d4400d825e051c0a7875306da014407c8080801304bc0c440018002004a001c12f02e5000600080e7000618f4015800100360072003c34500ad000e00f80018002016c04f80030072297a000c02b00020164083812f0002016400c80090006016c003800d005a009c00984710cbe00d40308c82801b016c243809f00f60042003c00100920162000c12f0012044c261805b0bfa17cc003809f005a049c000800d006a152400e901d01463f2433186f702d2194c08183d100f221743d48061082d00360038009001a004a000c007001204f4009800d008a0002006c0850c7a01a2000c5fd0032016c003809f005a007480e80a30cc6069434f8001006e025c3ae8d19018e3b42003c12f0be6) (ReplayFast.packedGroup 3 0xc243802b0042004c0028001001a0042002c005019a26bc00f800100da028c80e807f06060024002801d0dee008c52989cb13fa297c218808701d6149414e80cf02b6284c03380a50e2a014c003808101120abc154800f0115000600280008013289c002c0130042002400b800b0106023c45080050dbe189c06a803b009e0fb42e6801a800b002c0418003090e0024016808e800700840098649002a0024096812702f6009450f8029002e2284013842102ea0434392801f13da28744cf89bb007e001403a811b061e0494292874d0caa056c3ea87db0fb20294056889b100a15f44ea8a030006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27043 : (runProg 6 (evenMask 217) (s27043,get4 s27043 0) p27043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h79 h80 h84 h88 h98 h103
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1149,(R (R Z4990 u12 12) u76 76),Z1149,Z1149⟩,⟨(R u98 Z1967 98),Z6104,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u84 Z2669 84),(R Z7229 u88 88),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z244 u77 77),Z3767,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1354,(R (R Z5056 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u98 Z2180 98),Z6528,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2844,Z7607,Z2844,Z2844⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4111 u12 12) u60 60) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5580,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2310 45),(R Z6825 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3026,Z7846,Z3026,Z3026⟩⟩,⟨⟨(R Z958 u20 20),Z4707,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1788,Z5801,Z1788,Z1788⟩,⟨(R u113 Z2507 113),(R Z6974 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1195 u88 88),(R (R Z5006 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,(R Z6188 u88 88),Z2030,Z2030⟩,⟨Z2748,Z7312,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u72 72),Z3847,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,Z5163,Z1388,Z1388⟩,⟨Z2221,Z6636,Z2221,Z2221⟩,⟨Z2869,(R Z7661 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z671,Z4187,Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z5650 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3047⟩,⟨⟨(R u84 Z1024 84),(R (R Z4911 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1835,(R Z5850 u60 60),Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z7010,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R Z6355 u88 88),Z2067,Z2067⟩,⟨Z2776,Z7390,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z365 8),Z3882,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5459,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2241,Z6720,Z2241,Z2241⟩,⟨(R u113 Z2939 113),Z7708,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4462,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1583 93),(R Z5714 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2381,Z6894,Z2381,Z2381⟩,(R Z3100 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1857 98),(R Z5872 u60 60),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2587 49),Z7084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R (R Z5040 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R Z6452 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2810,Z7514,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4079 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,Z6770,Z2279,Z2279⟩,⟨Z2985,Z7797,Z2985,Z2985⟩⟩,⟨⟨(R Z905 u20 20),(R Z4559 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u98 Z1749 98),(R Z5744 u60 60),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2466,Z6946,Z2466,Z2466⟩,(R u64 Z3171 64)⟩,⟨⟨Z1114,(R (R Z4974 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1946 u34 34),Z6036,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2628,Z7137,Z2628,Z2628⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1158,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1158,Z1158⟩,⟨Z1978,Z6116,Z1978,Z1978⟩,⟨(R u84 Z2673 84),Z7257,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u8 Z262 8),Z3794,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1358,Z5100,Z1358,Z1358⟩,⟨Z2191,Z6580,Z2191,Z2191⟩,⟨(R u64 Z2849 64),(R Z7634 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4119 u12 12) u76 76),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1503 29),Z5586,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6831,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3031⟩,⟨⟨(R u84 Z968 84),Z4719,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5811 u60 60),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2512 113),(R Z6978 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),(R (R Z5010 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z6228,Z2035,Z2035⟩,⟨Z2754,(R Z7334 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z306 8),Z3855,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1396,(R Z5180 u60 60),Z1396,Z1396⟩,⟨Z2229,Z6656,Z2229,Z2229⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7668 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z696,Z4343,Z696,Z696⟩,⟨(R u93 Z1535 93),Z5671,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z6864,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3051⟩,⟨⟨(R u84 Z1031 84),(R (R Z4915 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 Z1845 98),Z5856,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2552 113),Z7017,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6404 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2780,Z7493,Z2780,Z2780⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3888,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1440,(R Z5465 u103 103),Z1440,Z1440⟩,⟨Z2247,Z6725,Z2247,Z2247⟩,⟨Z2965,Z7769,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z819 80),Z4527,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5720,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2393 45),Z6903,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u93 Z1083 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z5980,Z1861,Z1861⟩,⟨(R u49 Z2591 49),Z7089,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3401⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3735,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1330,(R (R (R Z5044 u12 12) u60 60) u76 76),Z1330,Z1330⟩,⟨(R Z2157 u34 34),(R Z6472 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2820,Z7539,Z2820,Z2820⟩⟩,⟨⟨Z476,(R (R Z4087 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1477 29),Z5528,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2290 u76 76),Z6798,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2989,Z7803,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z921 84),(R Z4627 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u98 Z1754 98),Z5749,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u80 Z2474 80),Z6952,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1121,(R (R Z4978 u12 12) u76 76),Z1121,Z1121⟩,⟨(R Z1950 u34 34),(R Z6055 u88 88),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7146,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,(R (R Z4998 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1984,Z6136,Z1984,Z1984⟩,⟨Z2705,Z7266,Z2705,Z2705⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨Z1368,Z5132,Z1368,Z1368⟩,⟨Z2209,Z6596,Z2209,Z2209⟩,⟨Z2853,(R Z7652 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u79 Z551 79),(R Z4159 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1507 29),(R Z5605 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z6848,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3035⟩,⟨⟨Z979,(R Z4727 u60 60),Z979,Z979⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5827 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2519 113),Z6984,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1205,(R (R Z5015 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u8 Z2040 8),Z6260,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2768,Z7362,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1407,Z5421,Z1407,Z1407⟩,⟨Z2233,Z6680,Z2233,Z2233⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7678 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4367,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1555 29),(R Z5699 u60 60),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6875,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3086⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z4919 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1849,(R Z5861 u60 60),Z1849,Z1849⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7029,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2082 u72 72),Z6424,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2785,(R Z7503 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z406,(R (R Z4066 u12 12) u76 76),Z406,Z406⟩,⟨Z1446,(R Z5478 u60 60),Z1446,Z1446⟩,⟨(R (R Z2267 u12 12) u60 60),Z6737,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2973,Z7773,Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4538,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1624 64),(R Z5728 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2411 109),Z6911,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z1099,(R (R Z4966 u12 12) u76 76),Z1099,Z1099⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u113 Z2605 113),(R Z7095 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3427⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1342,(R (R (R Z5048 u12 12) u60 60) u76 76),Z1342,Z1342⟩,⟨(R u98 Z2164 98),(R Z6488 u88 88),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2834 u103 103),Z7543,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z491,(R (R Z4099 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2294 u76 76),Z6810,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2994,Z7810,Z2994,Z2994⟩⟩,⟨⟨Z926,Z4671,Z926,Z926⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5767 u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2490 49),(R Z6959 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3216 64)⟩,⟨⟨Z1140,(R (R Z4982 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u98 Z1956 98),Z6072,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2660,Z7156,Z2660,Z2660⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1190,(R (R Z5002 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1999,Z6156,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z1377,(R Z5145 u60 60),Z1377,Z1377⟩,⟨Z2214,Z6616,Z2214,Z2214⟩,⟨Z2859,(R Z7656 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z562 u76 76),Z4175,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),(R Z5630 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6853,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3042⟩,⟨⟨(R u84 Z1017 84),(R (R Z4907 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R (R Z5832 u60 60) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z7003,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3672,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u8 Z1215 8),(R (R Z5019 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2046 8),Z6280,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2772,Z7373,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z357 8),Z3878,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1411,Z5442,Z1411,Z1411⟩,⟨Z2237,Z6704,Z2237,Z2237⟩,⟨(R u113 Z2927 113),Z7699,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4443,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1568 29),(R Z5706 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),(R Z6889 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3093⟩,⟨⟨Z1042,(R (R Z4954 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1853,(R Z5867 u60 60),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z7061,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1310,(R (R Z5036 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u109 Z2115 109),Z6440,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,(R Z7507 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4074 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1454 84),Z5501,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2271,Z6756,Z2271,Z2271⟩,⟨Z2979,Z7782,Z2979,Z2979⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u128 128),Z5738,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6920 u88 88),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1106,(R (R Z4970 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u109 Z1906 109),Z6016,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R Z7113 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R (R Z5052 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u98 Z2176 98),Z6512,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2839 u103 103),Z7553,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4106 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),Z5576,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R Z6821 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z7833,Z3012,Z3012⟩⟩,⟨⟨Z936,Z4691,Z936,Z936⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5786 u60 60),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2497 49),Z6965,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z1145 u88 88),(R (R Z4986 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1963 98),Z6084,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u84 Z2664 84),Z7202,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1153,(R (R Z4991 u12 12) u76 76),Z1153,Z1153⟩,⟨(R u98 Z1968 98),Z6108,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u84 Z2670 84),(R Z7231 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨Z1355,Z5092,Z1355,Z1355⟩,⟨(R u98 Z2182 98),Z6572,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u64 Z2845 64),Z7613,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R (R Z4114 u12 12) u76 76),Z512,Z512⟩,⟨Z1500,(R Z5581 u60 60),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R Z6826 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3028⟩,⟨⟨(R Z959 u20 20),(R Z4710 u60 60),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R Z5804 u60 60),Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R Z6975 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R (R Z5007 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,Z6192,Z2032,Z2032⟩,⟨Z2749,(R Z7320 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z299 u72 72),Z3849,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1390,(R (R Z5169 u60 60) u103 103),Z1390,Z1390⟩,⟨Z2223,Z6640,Z2223,Z2223⟩,⟨Z2872,(R Z7662 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z692 u16 16),Z4319,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6859,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3048⟩,⟨⟨(R u84 Z1025 84),(R (R Z4912 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1836,(R Z5851 u60 60),Z1836,Z1836⟩,⟨(R u113 Z2549 113),Z7011,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2068,(R Z6356 u88 88),Z2068,Z2068⟩,⟨Z2777,(R Z7489 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z366 8),Z3883,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5461 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2242,Z6722,Z2242,Z2242⟩,⟨Z2942,Z7710,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4467,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5717 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z6895,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u93 Z1076 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1858 98),Z5956,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R (R Z5041 u12 12) u76 76),Z1327,Z1327⟩,⟨(R Z2133 u97 97),(R Z6460 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2815,Z7531,Z2815,Z2815⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4082 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1471 29),Z5522,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2280,Z6771,Z2280,Z2280⟩,⟨Z2986,Z7798,Z2986,Z2986⟩⟩,⟨⟨(R Z906 u20 20),Z4595,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 Z1750 98),Z5745,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u80 Z2468 80),(R Z6947 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3183⟩,⟨⟨Z1116,(R (R Z4975 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1947 u34 34),Z6040,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2649 u60 60),Z7138,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R (R Z4995 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1980,Z6120,Z1980,Z1980⟩,⟨(R u84 Z2674 84),Z7259,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3795,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1359,Z5121,Z1359,Z1359⟩,⟨Z2197,Z6584,Z2197,Z2197⟩,⟨Z2850,(R Z7635 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z536 u12 12),Z4131,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1504 29),Z5592,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6833,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3032⟩,⟨⟨(R u84 Z969 84),(R Z4722 u60 60),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5814 u60 60),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2514 113),(R Z6979 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R (R Z5011 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u8 Z2037 8),Z6244,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2762,(R Z7335 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z307 8),Z3856,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1401,Z5182,Z1401,Z1401⟩,⟨Z2230,Z6660,Z2230,Z2230⟩,⟨(R Z2889 u88 88),(R Z7671 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z708 80),Z4355,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),(R (R Z5684 u60 60) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6869,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3080⟩,⟨⟨(R u84 Z1035 84),(R (R Z4916 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1846 98),(R Z5857 u60 60),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2553 113),Z7020,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6408,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2781,Z7495,Z2781,Z2781⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3889,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u84 Z1441 84),Z5469,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2253,Z6726,Z2253,Z2253⟩,⟨(R Z2968 u60 60),Z7770,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4531,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5722 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R Z6905 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1091,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1091,Z1091⟩,⟨Z1862,(R Z5984 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z7091,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3738,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1332,(R (R Z5045 u12 12) u76 76),Z1332,Z1332⟩,⟨(R Z2158 u34 34),(R Z6476 u88 88),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2822,Z7540,Z2822,Z2822⟩⟩,⟨⟨Z478,(R (R (R Z4091 u12 12) u76 76) u103 103),Z478,Z478⟩,⟨(R u29 Z1483 29),(R Z5529 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2291 u76 76),Z6801,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2990,Z7804,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z922 84),Z4651,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u98 Z1755 98),(R Z5750 u60 60),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u80 Z2476 80),Z6953,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1128,(R (R Z4979 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u98 Z1951 98),(R Z6056 u88 88),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7147,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1172,Z1172⟩,⟨Z1987,Z6140,Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z7267,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z3808,Z290,Z290⟩,⟨Z1369,(R Z5135 u60 60),Z1369,Z1369⟩,⟨Z2210,Z6604,Z2210,Z2210⟩,⟨(R u64 Z2855 64),(R Z7653 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u79 Z555 79),Z4163,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1508 29),Z5612,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z6849,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037⟩,⟨⟨Z980,Z4730,Z980,Z980⟩,⟨Z1818,(R Z5828 u103 103),Z1818,Z1818⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6986,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1209 8),(R (R Z5016 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2043 8),Z6264,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2769,Z7370,Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z5426,Z1408,Z1408⟩,⟨Z2234,Z6681,Z2234,Z2234⟩,⟨Z2893,(R Z7679 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z712 80),Z4374,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5701,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6876,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3087⟩,⟨⟨(R u84 Z1039 84),(R (R Z4920 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1850,(R Z5863 u60 60),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z7039,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),Z1304,Z1304⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨Z2787,(R Z7504 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4067 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1448 84),(R Z5496 u60 60),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6740,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2975,Z7774,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4539,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5729 u60 60) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6912,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1101,(R (R Z4967 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u45 Z1873 45),Z6004,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),(R Z7107 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3430⟩⟩,⟨⟨⟨Z218,Z3758,Z218,Z218⟩,⟨Z1343,(R (R Z5049 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2165,Z6500,Z2165,Z2165⟩,⟨(R Z2836 u103 103),Z7544,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,(R (R Z4101 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1488 93),Z5558,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6813,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2996,Z7818,Z2996,Z2996⟩⟩,⟨⟨Z927,Z4675,Z927,Z927⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5780 u60 60),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2491 49),Z6962,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3237⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z4983 u12 12) u76 76) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z1957 98),Z6073,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u84 Z2661 84),Z7158,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3595,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1191,(R (R Z5003 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2000,Z6164,Z2000,Z2000⟩,⟨(R u113 Z2720 113),Z7307,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3829,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1380,Z5158,Z1380,Z1380⟩,⟨Z2215,Z6620,Z2215,Z2215⟩,⟨(R u64 Z2860 64),(R Z7657 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4178 u60 60),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5631 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6854,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3043⟩,⟨⟨(R u84 Z1018 84),(R (R Z4908 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1826,(R Z5834 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z7004,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3675,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1216,(R (R Z5020 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u8 Z2048 8),Z6284,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2773,Z7375,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z359 8),Z3879,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1412,Z5448,Z1412,Z1412⟩,⟨Z2238,Z6713,Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z7700,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4447,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1580 93),Z5711,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6890,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3094⟩,⟨⟨(R u29 Z1044 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5869 u60 60),Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z7066,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,(R (R Z5037 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,(R Z7508 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4075 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1457 84),(R Z5503 u60 60),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2273,Z6758,Z2273,Z2273⟩,⟨Z2982,Z7785,Z2982,Z2982⟩⟩,⟨⟨Z900,Z4547,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5739,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6923,Z2435,Z2435⟩,Z3158⟩,⟨⟨Z1107,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1107,Z1107⟩,⟨(R (R Z1920 u97 97) u103 103),Z6020,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7119,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,(R (R Z5053 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u98 Z2177 98),Z6516,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2840,Z7559,Z2840,Z2840⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4107 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),Z5577,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),(R Z6822 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3017,Z7834,Z3017,Z3017⟩⟩,⟨⟨Z953,(R Z4698 u60 60),Z953,Z953⟩,⟨Z1765,(R Z5787 u60 60),Z1765,Z1765⟩,⟨(R u49 Z2502 49),Z6966,(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1146,(R (R Z4987 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1964,Z6088,Z1964,Z1964⟩,⟨Z2665,(R Z7203 u88 88),Z2665,Z2665⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(R (R Z4992 u12 12) u76 76),Z1154,Z1154⟩,⟨(R u98 Z1969 98),Z6113,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2671,(R Z7233 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z249 8),Z3774,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1356,Z5096,Z1356,Z1356⟩,⟨Z2185,Z6576,Z2185,Z2185⟩,⟨Z2846,Z7618,Z2846,Z2846⟩⟩,⟨⟨Z528,(R (R Z4115 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1501 29),Z5583,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R Z6827 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3029⟩,⟨⟨(R Z960 u20 20),(R Z4711 u60 60),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1791,Z5806,Z1791,Z1791⟩,⟨(R u113 Z2510 113),(R Z6976 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),(R (R Z5008 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2033,Z6200,Z2033,Z2033⟩,⟨Z2750,Z7323,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3852,Z300,Z300⟩,⟨Z1394,(R Z5170 u103 103),Z1394,Z1394⟩,⟨Z2224,Z6644,Z2224,Z2224⟩,⟨Z2878,(R Z7663 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z694 u16 16),Z4327,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5660 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),Z6861,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3049⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1837,Z5853,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z7014,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2070,Z6372,Z2070,Z2070⟩,⟨Z2778,Z7490,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z369 8),Z3884,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5462,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2243,Z6723,Z2243,Z2243⟩,⟨Z2946,Z7713,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4519,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5718,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2384 45),Z6896,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3102⟩,⟨⟨(R u93 Z1077 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1859 98),Z5960,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2589 49),Z7087,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R (R Z5042 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2136,(R Z6464 u88 88),Z2136,Z2136⟩,⟨Z2817,Z7533,Z2817,Z2817⟩⟩,⟨⟨Z459,(R (R Z4083 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1472 29),Z5526,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2282,Z6774,Z2282,Z2282⟩,⟨Z2987,Z7799,Z2987,Z2987⟩⟩,⟨⟨(R Z907 u20 20),Z4607,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 Z1751 98),(R Z5747 u60 60),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u80 Z2470 80),Z6950,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1118,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1118,Z1118⟩,⟨Z1948,Z6048,Z1948,Z1948⟩,⟨(R (R Z2650 u20 20) u60 60),Z7143,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1169,(R (R Z4996 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1982,(R Z6124 u88 88),Z1982,Z1982⟩,⟨Z2675,Z7260,Z2675,Z2675⟩⟩,⟨⟨Z267,Z3797,Z267,Z267⟩,⟨Z1360,Z5125,Z1360,Z1360⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,⟨(R u64 Z2851 64),(R Z7637 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4147,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1505 29),Z5602,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6834,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3033⟩,⟨⟨(R u84 Z971 84),(R Z4723 u60 60),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5815 u60 60),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2515 113),(R Z6980 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1203,Z1203⟩,⟨Z2038,(R Z6248 u88 88),Z2038,Z2038⟩,⟨Z2763,(R Z7336 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z310 8),Z3857,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1402,(R Z5184 u60 60),Z1402,Z1402⟩,⟨Z2231,Z6668,Z2231,Z2231⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7673 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4358 u60 60),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1552,(R Z5695 u60 60),Z1552,Z1552⟩,⟨(R u109 Z2356 109),Z6872,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3081⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z4917 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u98 Z1847 98),Z5859,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7022,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6416,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2782,Z7498,Z2782,Z2782⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4050 u12 12) u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1443,(R Z5470 u60 60),Z1443,Z1443⟩,⟨(R (R Z2265 u12 12) u60 60),Z6729,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),Z7771,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5726 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2396 45),Z6906,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1095,(R (R Z4964 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1864,Z5988,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z7092,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3739,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1335,(R (R Z5046 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2159,(R Z6480 u88 88),Z2159,Z2159⟩,⟨Z2828,Z7541,Z2828,Z2828⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4094 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1484 93),Z5532,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2292 u76 76),(R Z6806 u88 88),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2991,Z7806,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z923 84),Z4659,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u98 Z1756 98),(R Z5751 u60 60),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u80 Z2479 80),Z6954,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3209⟩,⟨⟨Z1138,(R (R Z4980 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1953,Z6068,Z1953,Z1953⟩,⟨(R (R Z2654 u20 20) u60 60),Z7150,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,(R (R Z5000 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1996,Z6144,Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z7273,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,⟨Z1370,Z5142,Z1370,Z1370⟩,⟨Z2211,Z6608,Z2211,Z2211⟩,⟨(R u64 Z2857 64),(R Z7654 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u79 Z556 79),Z4167,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1509 29),Z5613,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6850,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3038⟩,⟨⟨Z981,Z4731,Z981,Z981⟩,⟨Z1823,(R (R Z5829 u60 60) u103 103),Z1823,Z1823⟩,⟨Z2522,Z7001,Z2522,Z2522⟩,(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3651,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1210,(R (R Z5017 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2044,Z6268,Z2044,Z2044⟩,⟨Z2770,Z7371,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z354 8),Z3875,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,Z5434,Z1409,Z1409⟩,⟨Z2235,Z6683,Z2235,Z2235⟩,⟨(R u49 Z2895 49),(R Z7680 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z722 u77 77),Z4399,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R Z5702 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6885,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3088⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z4952 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1851,Z5865,Z1851,Z1851⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7054,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,(R Z7505 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z429,(R (R Z4070 u12 12) u76 76),Z429,Z429⟩,⟨(R u84 Z1450 84),Z5498,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2269,Z6743,Z2269,Z2269⟩,⟨Z2976,Z7776,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4542 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z5732,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2420 109),Z6914,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1102,(R (R Z4968 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u45 Z1886 45),Z6008,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),(R Z7109 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,(R (R Z5050 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u98 Z2170 98),Z6504,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2837 u103 103),Z7547,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z503,(R (R Z4102 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1489 93),(R (R Z5563 u60 60) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z6818 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,Z7824,Z2997,Z2997⟩⟩,⟨⟨Z929,Z4679,Z929,Z929⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5782,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2492 49),Z6963,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3254⟩,⟨⟨(R Z1143 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z1961 98),Z6076,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2662,Z7165,Z2662,Z2662⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z1192,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1192,Z1192⟩,⟨Z2001,Z6172,Z2001,Z2001⟩,⟨Z2731,(R Z7308 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u72 72),Z3830,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1382,Z5159,Z1382,Z1382⟩,⟨Z2217,Z6624,Z2217,Z2217⟩,⟨Z2863,(R Z7658 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4179 u60 60),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5644 u60 60),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z6856,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3044⟩,⟨⟨(R u84 Z1019 84),(R (R Z4909 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1827,(R (R Z5835 u60 60) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z7007,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨(R u8 Z1217 8),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2049 8),Z6288,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2774,Z7378,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z360 8),Z3880,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1413,Z5454,Z1413,Z1413⟩,⟨Z2239,Z6715,Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z7701,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4455,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1581 93),Z5712,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6892,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3098⟩,⟨⟨(R u29 Z1050 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u98 Z1855 98),(R Z5870 u60 60),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2578 49),Z7082,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R (R Z5038 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R Z6449 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,(R Z7509 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4077 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1462 u76 76),(R Z5506 u60 60),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2274,Z6759,Z2274,Z2274⟩,⟨Z2983,Z7788,Z2983,Z2983⟩⟩,⟨⟨Z901,Z4550,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5740 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2452 64),Z6925,(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R u64 Z3169 64)⟩,⟨⟨Z1108,(R (R Z4972 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7120,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1351,Z1351⟩,⟨Z2178,Z6520,Z2178,Z2178⟩,⟨Z2841,(R Z7570 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4109 u12 12) u60 60) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5578 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R Z6823 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z7835,Z3018,Z3018⟩⟩,⟨⟨Z954,Z4702,Z954,Z954⟩,⟨Z1770,(R (R Z5793 u60 60) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z6971 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z4988 u12 12) u60 60) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1965,Z6092,Z1965,Z1965⟩,⟨(R u84 Z2667 84),Z7207,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1155,(R (R Z4993 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1974,Z6115,Z1974,Z1974⟩,⟨(R u84 Z2672 84),(R Z7234 u88 88),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u8 Z261 8),Z3793,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1357,(R Z5099 u60 60),Z1357,Z1357⟩,⟨Z2189,Z6579,Z2189,Z2189⟩,⟨Z2847,Z7625,Z2847,Z2847⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4118 u12 12) u76 76),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1502 29),(R Z5584 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6830,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3030⟩,⟨⟨(R u84 Z967 84),Z4718,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1799,(R Z5808 u60 60),Z1799,Z1799⟩,⟨(R u113 Z2511 113),(R Z6977 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z5009 u12 12) u60 60) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2034 8),Z6224,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2752,(R Z7332 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z303 8),Z3854,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1395,Z5176,Z1395,Z1395⟩,⟨Z2225,Z6648,Z2225,Z2225⟩,⟨(R Z2887 u128 128),(R Z7667 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4335,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5664 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z6863,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3050⟩,⟨⟨(R u84 Z1030 84),(R (R Z4914 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1838,(R Z5854 u60 60),Z1838,Z1838⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7016,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5026 u12 12) u60 60) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6384,Z2073,Z2073⟩,⟨Z2779,Z7492,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z372 8),Z3886,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5464,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2244,Z6724,Z2244,Z2244⟩,⟨Z2953,Z7725,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4523 u103 103),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1592 93),Z5719,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z6898,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u93 Z1082 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1860 98),Z5968,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2590 49),Z7088,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3399⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1329,(R (R Z5043 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2152,(R Z6468 u88 88),Z2152,Z2152⟩,⟨Z2818,Z7534,Z2818,Z2818⟩⟩,⟨⟨Z465,(R (R Z4086 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1474 29),Z5527,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2285,(R Z6794 u88 88),Z2285,Z2285⟩,⟨Z2988,Z7801,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z920 84),Z4619,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 Z1752 98),Z5748,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2472,Z6951,Z2472,Z2472⟩,(R Z3206 u128 128)⟩,⟨⟨Z1119,(R (R Z4977 u12 12) u76 76),Z1119,Z1119⟩,⟨(R Z1949 u34 34),Z6052,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2651 u20 20),Z7145,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1170,(R (R Z4997 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1983,Z6128,Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z7261,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨Z1362,Z5126,Z1362,Z1362⟩,⟨Z2199,Z6592,Z2199,Z2199⟩,⟨Z2852,(R Z7638 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u79 Z550 79),Z4155,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1506 29),Z5604,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6837,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3034⟩,⟨⟨(R u84 Z972 84),(R Z4726 u60 60),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1815 u97 97),(R (R Z5825 u60 60) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2517 113),Z6983,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3642,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u8 Z1204 8),(R (R Z5014 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2039 8),Z6252,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2764,(R Z7341 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1406,(R Z5187 u60 60),Z1406,Z1406⟩,⟨Z2232,Z6676,Z2232,Z2232⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7674 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4362,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1554 29),Z5696,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6874,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3082⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4918 u12 12) u60 60) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u98 Z1848 98),(R Z5860 u60 60),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2555 113),Z7024,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6420,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2783,(R Z7501 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4051 u12 12) u76 76),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 Z1444 84),Z5475,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6736 u88 88),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2972 u60 60),Z7772,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5727 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6909,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z1096,(R (R Z4965 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1869,Z5996,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7093,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3741,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,(R (R Z5047 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2161 u34 34),(R Z6484 u88 88),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2831,Z7542,Z2831,Z2831⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4095 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),Z5536,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u76 76),Z6809,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2993,Z7808,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z924 84),Z4667,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 Z1757 98),Z5752,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2482 u128 128),Z6956,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3211⟩,⟨⟨Z1139,(R (R Z4981 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1954,Z6069,Z1954,Z1954⟩,⟨Z2659,Z7153,Z2659,Z2659⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1187,(R (R Z5001 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1998,Z6148,Z1998,Z1998⟩,⟨(R u113 Z2714 113),Z7278,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1374,Z5143,Z1374,Z1374⟩,⟨Z2213,Z6612,Z2213,Z2213⟩,⟨(R u64 Z2858 64),(R Z7655 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u79 Z557 79),Z4171,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1510 29),(R Z5628 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6851,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3041⟩,⟨⟨Z988,(R (R Z4906 u12 12) u76 76),Z988,Z988⟩,⟨Z1824,(R Z5830 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z7002,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1211 8),(R (R (R Z5018 u12 12) u60 60) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2045 8),Z6272,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2771,Z7372,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z356 8),Z3876,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1410,Z5441,Z1410,Z1410⟩,⟨Z2236,Z6692,Z2236,Z2236⟩,⟨(R u113 Z2921 113),Z7697,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4435,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1566 29),(R Z5705 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z6887,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3092⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z4953 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1852,(R Z5866 u60 60),Z1852,Z1852⟩,⟨Z2575,Z7059,Z2575,Z2575⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z6436,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R Z7506 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4071 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z5500 u60 60),Z1452,Z1452⟩,⟨Z2270,Z6755,Z2270,Z2270⟩,⟨Z2978,Z7777,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4543 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5735 u60 60),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6919,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1105,(R (R Z4969 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u109 Z1905 109),Z6012,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R Z7110 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,(R (R (R Z5051 u12 12) u60 60) u76 76),Z1347,Z1347⟩,⟨(R u98 Z2171 98),Z6508,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2838 u103 103),Z7552,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z504,(R (R Z4103 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1490 93),(R Z5574 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R Z6820 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z7825,Z2999,Z2999⟩⟩,⟨⟨Z934,Z4687,Z934,Z934⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5783 u60 60),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2493 49),Z6964,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1144 u88 88),(R (R Z4985 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1962 98),Z6080,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u84 Z2663 84),(R Z7176 u88 88),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R (R Z5005 u12 12) u76 76),Z1193,Z1193⟩,⟨Z2002,Z6184,Z2002,Z2002⟩,⟨Z2734,Z7311,Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),Z3843,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,(R Z5162 u60 60),Z1383,Z1383⟩,⟨Z2219,Z6632,Z2219,Z2219⟩,⟨Z2867,(R Z7660 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4183,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5647 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6857,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3046⟩,⟨⟨(R u84 Z1023 84),(R (R Z4910 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1828,(R Z5847 u60 60),Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z7009,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1221 8),(R (R Z5022 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2050 8),(R Z6353 u88 88),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2775,Z7383,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z363 8),Z3881,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1414,Z5458,Z1414,Z1414⟩,⟨Z2240,(R Z6719 u88 88),Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z7706,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4458 u60 60),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5713,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2365 109),Z6893,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u29 Z1051 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u98 Z1856 98),Z5871,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2579 49),(R Z7083 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R (R (R Z5039 u12 12) u60 60) u76 76),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R Z6451 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2809,(R Z7510 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4078 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),(R Z5507 u60 60),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2276,Z6766,Z2276,Z2276⟩,⟨Z2984,Z7789,Z2984,Z2984⟩⟩,⟨⟨(R Z904 u20 20),Z4551,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5742,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2457 u16 16),Z6930,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 Z3170 64)⟩,⟨⟨Z1111,(R (R Z4973 u12 12) u76 76),Z1111,Z1111⟩,⟨(R Z1945 u34 34),Z6032,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2626,Z7124,Z2626,Z2626⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R (R Z5055 u12 12) u60 60) u76 76),Z1353,Z1353⟩,⟨(R u98 Z2179 98),Z6524,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u64 Z2842 64),Z7597,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4110 u12 12) u60 60) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2307 45),(R Z6824 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3023 u60 60),Z7844,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z957 u20 20),Z4706,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1786,(R Z5795 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2506 113),(R Z6973 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3263⟩,⟨⟨Z1148,(R (R Z4989 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1966,Z6096,Z1966,Z1966⟩,⟨Z2668,(R Z7227 u88 88),Z2668,Z2668⟩,Z3542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27043 ok27043)
