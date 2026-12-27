import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s29045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408145) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 954868679756505152) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548469) (lf 8264961094718503436332) (lf 1548469) (lf 1548469)) (node (lf 119311441764553) (lf 90169349013516) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 783709903281045528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510321753) (lf 129751902421006) (lf 6510321753) (lf 6510321753))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11215908654132681343016) (lf 810733700068573212) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100344827939107644646129676) (lf 10403020812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 129753378816036) (lf 16040911015) (lf 16040911015))) (node (node (lf 48932092846089) (lf 963857187447791646) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 7527136360068471586846) (lf 4362543159) (lf 4362543159)) (node (lf 119311307530389) (lf 1044943973456347206) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 7969930279830390702118) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 954875276826345539) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292319) (lf 7896161321232462676012) (lf 12819292319) (lf 12819292319)) (node (lf 1007709) (lf 8707601870102859120652) (lf 1007709) (lf 1007709))) (node (node (lf 13624270987) (lf 3342663) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 7527136356769936703512) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 7896161326730020814902) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 7969822180245194080270) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 878307490654584856) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 900805692616146972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028331806791) (lf 1044920335231418382) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 16509747248) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667668) (lf 864785697394393132) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719529) (lf 8265105202209998159902) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002017000365523092) (lf 7231763262812585050120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 7969876246530466807864) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 6641530511643681980440) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 7527136368864564609070) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 1098955282677366796) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 918828892453707908) (lf 3539285) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8707709974640019669132) (lf 7379409283991684235292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8265105220901695832128) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 108861583835156) (lf 7047258181) (lf 7047258181))) (node (node (lf 47832447000599) (lf 810737553593761820) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 756691604051656734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 13154345028) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941709) (lf 114362497499206) (lf 1941709) (lf 1941709))) (node (node (lf 85837127663780156267462668) (lf 810743601377476654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499739) (lf 7379517376979811090472) (lf 499739) (lf 499739)) (node (lf 122610110881991) (lf 134149546344456) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872483031964266987576) (lf 8560262136579375169606) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 7084306412609045069848) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 7379517383576880857140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 9076842996352382992396) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739465) (lf 3473761) (lf 1006739465) (lf 1006739465)) (node (lf 131403384938639) (lf 7527046286976412385308) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 10402881584) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 108861718052886) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782210711) (lf 756694358199435294) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7527055295275178770462) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 91269867372582) (lf 14430134419) (lf 14430134419)) (node (lf 16040960233) (lf 7969741127546529169444) (lf 16040960233) (lf 16040960233))) (node (node (lf 999886538786652302) (lf 98961281540148) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 6641611587432091074604) (lf 1466539) (lf 1466539)) (node (lf 48934106603593) (lf 6051171644292049518604) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 1008911880586788928) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 119311441666201) (lf 107761535320076) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900803497552822404) (lf 3473729) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468587) (lf 6715425574329711493144) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 864791189248278582) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890961617) (lf 747675606690611214) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 7379517370382741323804) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 1062926485121359884) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 108862791794726) (lf 7047028777) (lf 7047028777))) (node (node (lf 10330573028832560971784) (lf 878296496611885096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 8265006123018195828766) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007239381) (lf 5239505895649074839560) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443547861) (lf 891813885987192880) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 1008918479804039244) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564831) (lf 7084360467899201519662) (lf 1564831) (lf 1564831)) (node (lf 1007699) (lf 7231871351402665394188) (lf 1007699) (lf 1007699))) (node (node (lf 5167751181) (lf 3391821) (lf 5167751181) (lf 5167751181)) (node (lf 90673421238059478307651620) (lf 8265006119719660945432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745161) (lf 7822320312737077985344) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925351) (lf 8560172033800502018062) (lf 1925351) (lf 1925351))) (node (node (lf 99516339626117) (lf 954846689523949592) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 918820091125661724) (lf 101716973740197) (lf 101716973740197)) (node (lf 61029271330887) (lf 85222083657748) (lf 61029271330887) (lf 61029271330887)) (node (lf 1639370194860933196) (lf 118759604551736) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 237595) (lf 900814494413422636) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 7895981175048344272936) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 8781289765007005958152) (lf 48934106488855) (lf 48934106488855)) (node (lf 974905) (lf 8781541992974418231352) (lf 974905) (lf 974905)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 7895909108658213191704) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 7305793435686459179020) (lf 6510321693) (lf 6510321693))) (node (node (lf 5301854223) (lf 3473751) (lf 5301854223) (lf 5301854223)) (node (lf 61026184060967) (lf 7895918118056491204636) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 963880277192065096) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 129752305074196) (lf 7852564549) (lf 7852564549))) (node (node (lf 84023517546404981246148614) (lf 878307490923020316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 6641602572536254922782) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 15570526312) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 135253218738246) (lf 15906480301) (lf 15906480301))) (node (node (lf 990895282651873428) (lf 878307492130979886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007679) (lf 7822284270745919422504) (lf 1007679) (lf 1007679)) (node (lf 135804250415255) (lf 882780298319101960) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443613373) (lf 8707836094666878156880) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 6641602569237720039448) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 7527136372163099492404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338127) (lf 7305586271203111387150) (lf 6510338127) (lf 6510338127))) (node (node (lf 5435940873) (lf 3211625) (lf 5435940873) (lf 5435940873)) (node (lf 1071961176664260750) (lf 8264916049926136627228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980235) (lf 10402988040) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 135249997512726) (lf 7047274567) (lf 7047274567))) (node (node (lf 7896026202252887867526) (lf 783713201077731358) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 108862053597232) (lf 46734814781461) (lf 46734814781461)) (node (lf 130857723298000) (lf 7305739405685070168100) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 303139) (lf 864791188510081078) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 783720898397323308) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348761) (lf 7969633027961332547596) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 109962102161480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 900814488709169196) (lf 4228309039) (lf 4228309039)) (node (lf 123709622395033) (lf 127552744914956) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 900812294652502148) (lf 3178821) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15772016811) (lf 7896017195049270280216) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709958062288) (lf 882783596853985294) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 46731190542357) (lf 711652308504789016) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 10403037198) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 12348489776) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094462601) (lf 864783498371137576) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 918821190637289502) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771093) (lf 6789032397843495747592) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 972885277557686320) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 123158389325902) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115624304824) (lf 7896017207143898185774) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810635) (lf 9076545758776975998988) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049477) (lf 3359055) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 1008889885857792024) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 7822338327135587500096) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 7969930266636251168782) (lf 1990891) (lf 1990891))) (node (node (lf 7822122132367603810436) (lf 711654507528044572) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 963856087936253980) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 738675561106538518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639370194458083372) (lf 134152767569976) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1302683) (lf 94568939372588) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 7527055300772736909352) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426780905495) (lf 91268592222216) (lf 65426780905495) (lf 65426780905495)) (node (lf 958553) (lf 7969885260326791331908) (lf 958553) (lf 958553)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 6715326495137909162008) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042086981) (lf 918829986730311726) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 9002893890470824935436) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 7527028272577902870556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035209) (lf 963882476215320652) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 9002758786880050085908) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615985504407) (lf 918820090991370268) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 7527046288075924013086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 16509788278) (lf 15101206729) (lf 15101206729)) (node (lf 13503516619794991923246) (lf 135254426697816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10551816850382935736334) (lf 107214061289518) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 7896107275837910876200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 7674674271766769500168) (lf 135804116066455) (lf 135804116066455)) (lf 15839494332))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 774702704026288152) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 8265006135112823734324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6375989279) (lf 91268994875406) (lf 6375989279) (lf 6375989279))) (node (node (lf 5436219405) (lf 3244397) (lf 5436219405) (lf 5436219405)) (node (lf 3288719405) (lf 7379481341585722294300) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 882790748243132424) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 8781623039076013375510) (lf 7986798663) (lf 7986798663))) (node (node (lf 13745439023113) (lf 878301993499017246) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 810734799580200990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 130852286480432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15973810384) (lf 7969885242734605287460) (lf 15973810384) (lf 15973810384))) (node (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 7084360466799689891884) (lf 4094074909) (lf 4094074909)) (node (lf 6510288981) (lf 81373255860236) (lf 6510288981) (lf 6510288981)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1008916274136809539) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627771322520) (lf 6125057699778824273932) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 9597722763) (lf 3162439) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 7527091320773662916632) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 7896125297933001785398) (lf 48933703852101) (lf 48933703852101)) (node (lf 827427) (lf 1044913185855242254) (lf 827427) (lf 827427))) (node (node (lf 86321931657363) (lf 810731500307120152) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 7822284264148849655836) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 882790748645785614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 14496235568) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280490633) (lf 1008913530189774888) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 963857187447881758) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 8559919828922833928200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 1044953867785797680) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1008923970718318659) (lf 1384489) (lf 1384489)) (node (lf 12953567416) (lf 7527091332868290822190) (lf 12953567416) (lf 12953567416)) (node (lf 1826971) (lf 936825693676109836) (lf 1826971) (lf 1826971))) (node (node (lf 918820095354028164) (lf 3539279) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 846771849111306380) (lf 6346391615862070296604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 963875879145553984) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 82473304375316) (lf 1990819) (lf 1990819))) (node (node (lf 7822230220957885309060) (lf 774704902311346204) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 6346436652957855711262) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 1269808) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 118760409858116) (lf 15906726061) (lf 15906726061))) (node (node (lf 10478020865789331144716) (lf 963864884029186092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845361676440) (lf 8264925063722461151272) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103367511405016791359471638) (lf 108860778528776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 860249) (lf 8560262135479863541828) (lf 860249) (lf 860249)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 1008901980485697582) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 8560262104693537964044) (lf 14832804045) (lf 14832804045))) (node (node (lf 95667109314694) (lf 3318163) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971431) (lf 6641602571436743295004) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 1008922871206674510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 91269531746326) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171532435) (lf 963859940924637212) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 8264916051025648255006) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 891802896575283236) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 135255903092846) (lf 16040911023) (lf 16040911023))) (node (node (lf 86441664369572064459407374) (lf 1008913530592428078) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 963862685006020648) (lf 1548443) (lf 1548443)) (node (lf 9076770979996205891734) (lf 7969885227341442498568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16510599358))) (node (node (node (lf 2751668233) (lf 3391803) (lf 2751668233) (lf 2751668233)) (node (lf 828755251310133384) (lf 6641611576436974796824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575462789314) (lf 7896125296833490157620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1827031) (lf 108861181181966) (lf 1827031) (lf 1827031))) (node (node (lf 1225023082331226124) (lf 3285391) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 35737416605737) (lf 8264925057125391384604) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939109294114947140) (lf 1044920334828765192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 108862657576996) (lf 15638257863) (lf 15638257863))) (node (node (lf 48929945346057) (lf 89620801503262) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 7527091324072197799966) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 936856485035114564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 972868784883105830) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044227608610) (lf 918839882200670272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 8264952087519248678956) (lf 12953559197) (lf 12953559197)) (node (lf 6510288969) (lf 7969660049559096819724) (lf 6510288969) (lf 6510288969)) (lf 3293449))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 954870336271843392) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 7379562415175108132908) (lf 12684992669) (lf 12684992669)) (node (lf 119311441764505) (lf 91268860657676) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 92919001325701) (lf 3375425) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 7822203197156533583896) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 6510288977) (lf 130851414065166) (lf 6510288977) (lf 6510288977))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 7896017197248293535772) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 9396248588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 135250937036836) (lf 16577781959) (lf 16577781959))) (node (node (lf 10330428896601853558792) (lf 1008893184392585246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655849) (lf 864777995108745246) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 1071965573368102982) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852433461) (lf 8707836071577133973542) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1089541) (lf 3473693) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 963882476215304259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 8265096202707324796972) (lf 1564855) (lf 1564855)) (node (lf 778323) (lf 9002749775282748817420) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 864774696573861912) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 7305793436785970806798) (lf 1990885) (lf 1990885))) (node (node (lf 117108525703317) (lf 900803493190197272) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 7822320292945868685340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 1071941932995690510) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 107764488110136) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850667656) (lf 864785690951942188) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 6420241649148895789096) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834291348) (lf 7305550239107557474312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 8560172056890246201400) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 7379400274593406222360) (lf 31339370061863) (lf 31339370061863)) (node (lf 680003) (lf 864786791201767470) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 7231952416195958210572) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 7526983236581629083676) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311039013061) (lf 918844280381472840) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 114359142055956) (lf 7047258149) (lf 7047258149))) (node (node (lf 47832446984211) (lf 810733699330375708) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 7895963155152276619294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436465225) (lf 13288824902) (lf 5436465225) (lf 5436465225)) (node (lf 1941677) (lf 118760544075846) (lf 1941677) (lf 1941677))) (node (node (lf 103914386137229) (lf 819750794189783086) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007677) (lf 819747496393097256) (lf 1007677) (lf 1007677)) (node (lf 122610110881943) (lf 135249057988616) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007731) (lf 8707836089169320017990) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678565896) (lf 7379454317788934766616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7822338331541218279556) (lf 819754093462863924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810589) (lf 9003074034455920082956) (lf 1810589) (lf 1810589))) (node (node (lf 3288457229) (lf 3514795) (lf 3288457229) (lf 3288457229)) (node (lf 855780147877691534) (lf 774704903049543708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7181295691) (lf 698136016694919176) (lf 7181295691) (lf 7181295691)) (node (lf 9003074085041038983332) (lf 114359276273686) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6715326495144419672198) (lf 878294296917508126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 783713201815928862) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 891803996086911014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040960209) (lf 828752495148138532) (lf 16040960209) (lf 16040960209))) (node (node (lf 999903581552459926) (lf 954862082686738484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 5973401685) (lf 639588116121894924) (lf 5973401685) (lf 5973401685)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 1008911876090257472) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493385) (lf 108861046964236) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 900812293645844612) (lf 3506497) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611234443) (lf 7084360455804573614104) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 7305658328797149446158) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7527091322972686172188) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 1098963530625744908) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 114360350015526) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122774184073) (lf 783718705078321192) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 7527172388865490616350) (lf 4362543157) (lf 4362543157)) (node (lf 121510599237781) (lf 5460866824533992112136) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443547829) (lf 936849882931986480) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 116553870327875) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7527082325669036064814) (lf 1581121) (lf 1581121)) (node (lf 104576584825608356753915930) (lf 7305658327697637818380) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217805837) (lf 3440973) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 7896125281440327368728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 99135754527527676485877828) (lf 7896107289032050409536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 7674737325460087685134) (lf 1990887) (lf 1990887))) (node (node (lf 117108525670533) (lf 963853888912908312) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 7822338307344378200092) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232104501263) (lf 81372115238932) (lf 52232104501263) (lf 52232104501263)) (node (lf 1639370194860933164) (lf 127555697705016) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 253979) (lf 900814488306475052) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 8264916056523206393896) (lf 101716973658265) (lf 101716973658265)) (node (lf 65426915254295) (lf 81372987424776) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 7969930289725995352120) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 8264843990133075312664) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 7527172397661583638574) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 7969876222341210996748) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301985295) (lf 3490135) (lf 5301985295) (lf 5301985295)) (node (lf 61026184060943) (lf 8264852999531353325596) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 1008916274136858696) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 135249863294996) (lf 7852564517) (lf 7852564517))) (node (node (lf 84023517546408279781031942) (lf 900809546141335580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 6715389548831227346974) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 15838961772) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999))) (node (node (lf 990895282651873420) (lf 900815587818102830) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 7896071247040891846696) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 891787497708060680) (lf 135804116164807) (lf 135804116164807)) (node (lf 16376496348) (lf 8781623070961850581072) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 6715389545532692463640) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 864790089736650804) (lf 1630279) (lf 1630279)) (node (lf 6510338079) (lf 7674521152677973508110) (lf 6510338079) (lf 6510338079))) (node (node (lf 5436219407) (lf 3309929) (lf 5436219407) (lf 5436219407)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772246155) (lf 738675560167014408) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026205551489900678) (lf 878297595452440606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7084360459103108497438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 114359611818032) (lf 64327403610181) (lf 64327403610181)) (node (lf 15973843176) (lf 7969822192339821985828) (lf 15973843176) (lf 15973843176))) (node (node (lf 319523) (lf 878307492667850806) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 7822203208151649861676) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 8559928838321111941132) (lf 5973401673) (lf 5973401673)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 109956397858883) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 8265042159511796252716) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905638600) (lf 129751768203276) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 8264952076524132401176) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 8265042165009354391606) (lf 57730333745223) (lf 57730333745223)) (node (lf 123709823844560) (lf 891790796242944014) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 46732801155093) (lf 756694357796782104) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 7379562406379015110684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 738675560569667598) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241449) (lf 13153894448) (lf 15638241449) (lf 15638241449))) (node (node (lf 119307280507017) (lf 878307491728326696) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 7822338308443889827870) (lf 35737953443865) (lf 35737953443865)) (node (lf 134705007206597) (lf 7231754255613330292744) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 972886377069330480) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 963886874261880899) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115624304824) (lf 8264952088618760306734) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810587) (lf 828739301008605196) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835717) (lf 3408207) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 7896161310237346398232) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 7896125303430559924288) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 8560226076996030562318) (lf 1925315) (lf 1925315))) (node (node (lf 7822230220957885309074) (lf 756694358065217564) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 1008892084881047580) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465358) (lf 936833944711200790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941739) (lf 135252279214136) (lf 1941739) (lf 1941739))) (node (node (lf 1269907) (lf 94563235029036) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 783718699374067752) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103367511432038939215151174) (lf 9127198728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958521) (lf 8560181070686570725444) (lf 958521) (lf 958521)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 7969885229540465754124) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911367) (lf 3440987) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 7895963154052764991516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 1008918473160114252) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 1098959680723877908) (lf 15638241477) (lf 15638241477))) (node (node (lf 118208171548823) (lf 918841536836894748) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 774706002561171486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 90170355744804) (lf 123159329734856) (lf 123159329734856)) (node (lf 1958123) (lf 130857453863016) (lf 1958123) (lf 1958123))) (node (node (lf 10551960965571011592206) (lf 954858784151855150) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 8265042157312772997160) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571270) (lf 7305793433487435923464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 134156258083004))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 7822194189957278826520) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321431) (lf 9529851918) (lf 15101321431) (lf 15101321431))) (node (node (lf 5436219401) (lf 3309933) (lf 5436219401) (lf 5436219401)) (node (lf 35737416622121) (lf 7527055294175667142684) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 891797947497889800) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 91270471270436) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759301653) (lf 864777994370547742) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 8264952079822667284510) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 936849882931986459) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15839592656) (lf 8707836070477622345764) (lf 15839592656) (lf 15839592656))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 6124985642184786214924) (lf 5973385289) (lf 5973385289)) (lf 3178761)))) (node (node (node (node (lf 1597579) (lf 3522841) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1008916280780783688) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 778333) (lf 738667307924226060) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3211591) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 819738700300075032) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 8265060179407863906358) (lf 57729796874309) (lf 57729796874309)) (node (lf 876647) (lf 1062927584633159694) (lf 876647) (lf 876647))) (node (node (lf 99516339626131) (lf 819738699561877528) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 7896071240443822080028) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 891797947900542990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 15570108464) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007061) (lf 783720904101576748) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719541) (lf 1008893184392675358) (lf 106115288719541) (lf 106115288719541)) (node (lf 8117540287063797563540) (lf 78074452492296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 1062968266563715120) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1008923977362178134) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953551032) (lf 819750794927980590) (lf 12953551032) (lf 12953551032)) (node (lf 1728715) (lf 972854491231944716) (lf 1728715) (lf 1728715))) (node (node (lf 918828891447050372) (lf 3375445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877763674276) (lf 6420178592157042720796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 1008911876090347584) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1237015) (lf 878296495806578716) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 6420223629252828135454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523156041) (lf 1007664) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 127556503011396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164980977407000588) (lf 1008900885470511148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 7379508369780556333096) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 114358336749576) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 860217) (lf 8707836088069808390212) (lf 860217) (lf 860217)))) (node (node (node (lf 2617434119) (lf 3522863) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061833) (lf 7895918115857467949080) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 8265096203806836424750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810645) (lf 8707836057283482812428) (lf 1810645) (lf 1810645))) (node (node (lf 95668115988618) (lf 3375457) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 1008923970718318670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 10066722838) (lf 15906676901) (lf 15906676901))) (node (node (lf 118209782145171) (lf 963856087936163868) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 6641611579735509680158) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 972867689868099620) (lf 16309199059) (lf 16309199059)) (node (lf 1958063) (lf 135256305746036) (lf 1958063) (lf 1958063))) (node (node (lf 105014031999119) (lf 864790095440904244) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 1008898681950814248) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061472918) (lf 8560181037701221892104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 15973728446))) (node (node (node (lf 4899151881) (lf 3440955) (lf 4899151881) (lf 4899151881)) (node (lf 1044936279962468516) (lf 6715398552731947221016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 963880284776317062) (lf 8265060178308352278580) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 14967038111) (lf 114358739402766) (lf 14967038111) (lf 14967038111))) (node (node (lf 1225023082331226120) (lf 3342703) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 3288703017) (lf 7084360458003596869660) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 114360215797796) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759285257) (lf 86866653634590) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 819741998834958366) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 972885282054144068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 7305739406784581795878) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 918841539252813888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 7084369473998944649260) (lf 1581245) (lf 1581245)) (node (lf 6510288921) (lf 8559955859918876213260) (lf 6510288921) (lf 6510288921)) (lf 3326217))))) (node (node (node (node (node (lf 1106053) (lf 3457297) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 963875879145463872) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548461) (lf 7527136367765052981292) (lf 1548461) (lf 1548461)) (node (lf 123709622509769) (lf 9395634188) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110512261243017) (lf 3408193) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 7895990173451506008088) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 12986944728738600517712) (lf 135249460641806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 85221546786828) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 11140464678) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330573028832560988180) (lf 1008913529518686238) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 7822284265248361283614) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 1044949473161969744) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 8781623047872106397734) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 1008918477656555596) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 1007711) (lf 747674507178983436) (lf 1007711) (lf 1007711))) (node (node (lf 3020136461) (lf 3424585) (lf 3020136461) (lf 3020136461)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7527172407557188288576) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876163) (lf 7674728318260832927758) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190661) (lf 918817891968114712) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 7896107269240841109532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197556295) (lf 738675560972320788) (lf 61028197556295) (lf 61028197556295)) (node (lf 1071986469458493610) (lf 108863999754296) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 972878684850651272) (lf 878307491996762156) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 7084324435803647606824) (lf 101717107875993) (lf 101717107875993)) (node (lf 1761367) (lf 7969633025762309292040) (lf 1761367) (lf 1761367)) (node (lf 974953) (lf 8560181064089500958776) (lf 974953) (lf 974953)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 7526974227183351070744) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 7822284274044454305838) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 7674674273965792755724) (lf 6510321749) (lf 6510321749))) (node (node (lf 3154239499) (lf 3408215) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 711654508266242076) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7822338331533634011208) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 118757188632596) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447049751) (lf 864780749122306076) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 8264898036627138740254) (lf 1499191) (lf 1499191)) (node (lf 6510223439) (lf 13288562758) (lf 6510223439) (lf 6510223439)) (node (lf 15906480301) (lf 127556637229126) (lf 15906480301) (lf 15906480301))) (node (node (lf 846763051944411276) (lf 864786796906020910) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 7896026211044618059816) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007723) (lf 9002983994349209714758) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 81373390077966) (lf 1826911) (lf 1826911))) (node (node (lf 5435940877) (lf 3162467) (lf 5435940877) (lf 5435940877)) (node (lf 1071961176664260774) (lf 7822194192156302082076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302214667) (lf 698139315229851656) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 118757322850326) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 774708756708950046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7822203200455068467230) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 936839992360697894) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 972867685371478052) (lf 16040927441) (lf 16040927441))) (node (node (lf 999903581552459918) (lf 1008905279020490804) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 855787295240175770) (lf 7379481350381815316524) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 48934106603545) (lf 7231763265011608305676) (lf 48934106603545) (lf 48934106603545)) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493337) (lf 114358605185036) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7379454317793297612932) (lf 3522881) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 7527082313574408159256) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958095064) (lf 7969741115451901263886) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 819740899323330588) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 698139315632504846) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462613) (lf 878297596123529256) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 900806792127774750) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771141) (lf 76974940848136) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443416757) (lf 1062950674377408560) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 117653516173379) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 810743595673223214) (lf 4362543153) (lf 4362543153)) (node (lf 1827037) (lf 7969741114352389636108) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 3457357) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 8265060162915189489688) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135164195684672269221896) (lf 8265042170506912530496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 7969885230639977381902) (lf 1892547) (lf 1892547))) (node (node (lf 117110136348821) (lf 1008889885857701912) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 7896125283639350624284) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197523471) (lf 882790749048438804) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429720636300764741676) (lf 129754720993336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 221203) (lf 918828892922937388) (lf 221203) (lf 221203)) (node (lf 106115288604825) (lf 7084333443002902364200) (lf 106115288604825) (lf 106115288604825)) (node (lf 47834326425623) (lf 82472499068936) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986683961) (lf 8707836081472738623544) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 900815588220796974) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 8560172032700990390284) (lf 6241820701) (lf 6241820701))) (node (node (lf 43433863536651) (lf 3539287) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 738671705970737172) (lf 6778560549) (lf 6778560549))) (node (node (lf 87421443301523) (lf 900805692213452828) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638307581975) (lf 7084324430306089467934) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432137) (lf 16509747227) (lf 14027432137) (lf 14027432137)) (node (lf 1648378493627318350) (lf 135253889826896) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 8117414155484147122316) (lf 918829986596020270) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417819) (lf 8265006128515753967656) (lf 417819) (lf 417819)) (node (lf 135804116164759) (lf 972852292208689160) (lf 135804116164759) (lf 135804116164759)) (node (lf 16376496316) (lf 8781713147352444665944) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 7084324427007554584600) (lf 128105521160359) (lf 128105521160359)) (node (lf 47834058006599) (lf 7822284277342989189172) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 7969669057857863204878) (lf 6376054863) (lf 6376054863))) (node (node (lf 3288440841) (lf 3342697) (lf 3288440841) (lf 3288440841)) (node (lf 26941189365801) (lf 6715398554930970476572) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053954476615417994) (lf 747682759421771784) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 7231952421693516349462) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7379508364282998194206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 118757658394672) (lf 48933972254741) (lf 48933972254741)) (node (lf 130857723298000) (lf 7305793448880598712356) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1351843) (lf 100060793167926) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 7895990184446622285868) (lf 4362575901) (lf 4362575901)) (node (lf 48934106505241) (lf 8707502790911056789516) (lf 48934106505241) (lf 48934106505241)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 109964249645128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 918828887218683948) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905638552) (lf 134149814779916) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7084369463003828371480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 918834384776822838) (lf 48933166964745) (lf 48933166964745)) (node (lf 843877) (lf 936826793187737614) (lf 843877) (lf 843877))) (node (node (lf 46732801187861) (lf 774708756306296856) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7527136358968959959068) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 747682759824424974) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638012073) (lf 13288128560) (lf 15638012073) (lf 15638012073))) (node (node (lf 119309428007063) (lf 107213658636328) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543145) (lf 8265060166213724373022) (lf 4362543145) (lf 4362543145)) (node (lf 121510330671253) (lf 7305541231908302716936) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 1044943972181000240) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1008922871206674499) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 7084369475098456277038) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827027) (lf 882782497342357516) (lf 1827027) (lf 1827027))) (node (node (lf 112711552966797) (lf 3440975) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 8560262105793049591822) (lf 1925283) (lf 1925283))) (node (node (lf 7822230218758660702340) (lf 878294296783290396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 8265096193911231774748) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929432590) (lf 11007123492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 108864805060676) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269899) (lf 954857684640227372) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 7822203205952626606120) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103366625961301253300994070) (lf 101164197019656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 9002902928456405270596) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 31338833158153) (lf 7526983234382605828120) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 954858784151945262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 8707754992490189996044) (lf 1843421) (lf 1843421))) (node (node (lf 783713206178758790) (lf 3473755) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 8264898035527627112476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769540) (lf 8265096220299510841420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 8560181044298291658772) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615582834823) (lf 85767142006812) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 7822194193255813709854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 828752501791981604) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 135255500439656) (lf 16040943791) (lf 16040943791))) (node (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 918826688195428392) (lf 1548467) (lf 1548467)) (node (lf 8191327264458147414166) (lf 7969876220142187741192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16510730462))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 7895981166252251250712) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 918833285265195060) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843423) (lf 101164599672846) (lf 1843423) (lf 1843423))) (node (node (lf 1225005487863463944) (lf 3162479) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 3288719401) (lf 783712102304301084) (lf 3288719401) (lf 3288719401)) (node (lf 44535388872717) (lf 936833943771676680) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 11006246948) (lf 16040927463) (lf 16040927463))) (node (node (lf 48929945346069) (lf 878307491057238046) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 7084369466302363254814) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 936849885817864248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 8781623046772594769956) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 900825483422752832) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 810742496161595436) (lf 12953559221) (lf 12953559221)) (node (lf 48933972287513) (lf 666609713886167052) (lf 48933972287513) (lf 48933972287513)) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 112155421147203) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 963864884029276204) (lf 1581247) (lf 1581247)) (node (lf 761939) (lf 7231862344203410636812) (lf 761939) (lf 761939))) (node (node (lf 13624254603) (lf 3227975) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 8264961083723387158552) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 963870381587415094) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 7305739393590442262542) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108525670547) (lf 864780748853870616) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 936833944174329870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 15838576688) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 878297596391964716) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974313) (lf 7896161313535881281566) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002018649834406036) (lf 6124958618387998687240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 1071975465952673840) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 5829873772398985314328) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 1044912086343614476) (lf 1728667) (lf 1728667))) (node (node (lf 918828892453707914) (lf 3391829) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 7896161332227578953792) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 9932505108) (lf 7315726437) (lf 7315726437))) (node (node (lf 30238650343447) (lf 783715955829489692) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 6715371534432717832222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 12349300792) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941733) (lf 134153572876356) (lf 1941733) (lf 1941733))) (node (node (lf 10478164998020038606868) (lf 1008900880973979692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499763) (lf 8264952085320225423400) (lf 499763) (lf 499763)) (node (lf 119311441748167) (lf 118756383326216) (lf 119311441748167) (lf 119311441748167)) (node (lf 729145) (lf 8781623064364780814404) (lf 729145) (lf 729145)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 57728186064937) (lf 8264852997332330070040) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 8265105211006091182126) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 8781623033578455236620) (lf 14832803997) (lf 14832803997))) (node (node (lf 95668115988614) (lf 3408225) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015105872015) (lf 7084324429206577840156) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 8265105231896812109908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 101165136543766) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985488007) (lf 1008892084880957468) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 7084333437505344225310) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1044925283906158628) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 747687701318516772) (lf 16040943791) (lf 16040943791))) (node (node (lf 122606218043535) (lf 864790088998453300) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564843) (lf 8265096200508301541416) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 8560262102494514708488) (lf 1777753) (lf 1777753)) (lf 135255903944894))) (node (node (node (lf 4899282953) (lf 3473723) (lf 4899282953) (lf 4899282953)) (node (lf 1044928033423917192) (lf 7084333434206809341976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035937878814244998) (lf 963869282075787316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1826975) (lf 118756785979406) (lf 1826975) (lf 1826975))) (node (node (lf 1225023082331209736) (lf 3482023) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4362477613) (lf 7379508363183486566428) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 1098963530357309448) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 118758262374436) (lf 16577847527) (lf 16577847527))) (node (node (lf 48929945329673) (lf 107212987547678) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558569) (lf 8264961087021922041886) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307530437) (lf 1044942876092203076) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 7969822193439333613606) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 105558351306816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 7379517379178834346028) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 82472767504396) (lf 5973286937) (lf 5973286937)) (lf 3457291))))) (node (node (node (node (node (lf 1138821) (lf 3490065) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 963877535526600768) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548445) (lf 864785691690139692) (lf 1548445) (lf 1548445)) (node (lf 123709622509721) (lf 101164465455116) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 756688309476966532) (lf 3440961) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154485291) (lf 8264925054926368129048) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 7527136373262611120182) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179345) (lf 738668407435853838) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 7084369465202851627036) (lf 3557187603) (lf 3557187603)) (node (lf 114912724082829) (lf 936833944040112140) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 101166210285606) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573028832560988168) (lf 774711505823563816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542185) (lf 7896071241543333707806) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510599237829) (lf 1071971070926241872) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662517) (lf 882806686598234160) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 1008918473160097859) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564847) (lf 6715425586424339398702) (lf 1564847) (lf 1564847)) (node (lf 680011) (lf 6789149493632830849036) (lf 680011) (lf 680011))) (node (node (lf 5167620109) (lf 3375437) (lf 5167620109) (lf 5167620109)) (node (lf 90671650296583557193433100) (lf 7896071238244798824472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 900825483825446976) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 7969876223440722624526) (lf 1876131) (lf 1876131))) (node (node (lf 117110136316053) (lf 83568118751256) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 8265042150715703230492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 43435743043599) (lf 738671711003901972) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 114361557975096) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 900814488306286627) (lf 1269787) (lf 1269787)) (node (lf 106115288703145) (lf 7527046293573482151976) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426915254343) (lf 8559928836122088685576) (lf 65426915254343) (lf 65426915254343)) (node (lf 974937) (lf 8707755016679445807160) (lf 974937) (lf 974937)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 702645109988229144) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 7896071250339426730030) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 9076626823570268815372) (lf 6510321741) (lf 6510321741))) (node (node (lf 3154370575) (lf 3424599) (lf 3154370575) (lf 3154370575)) (node (lf 26941189316623) (lf 7822131141761518780444) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 8265060189303468556360) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 127553281785876) (lf 7315693605) (lf 7315693605))) (node (node (lf 84023517438318590189256710) (lf 864776894858919964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796967) (lf 6420241643651337650206) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 13959913552) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 134153707094086) (lf 15906676941) (lf 15906676941))) (node (node (lf 990878240020267148) (lf 864786790463569966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 8264961092519480180776) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 828737101985349640) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443613405) (lf 8560262142076933308496) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 6420241640352802766872) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 7379562419573154644020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338135) (lf 82472901722126) (lf 6510338135) (lf 6510338135))) (node (node (lf 3288457225) (lf 3178857) (lf 3288457225) (lf 3288457225)) (node (lf 1071952929991475342) (lf 7895981168451274506268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15772262603) (lf 698140414741495816) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 127553416003606) (lf 7449944167) (lf 7449944167))) (node (node (lf 7896026205551489900690) (lf 783715955963707422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158341) (lf 107762541953072) (lf 64327135158341) (lf 64327135158341)) (node (lf 15906709713) (lf 7231952429390097743908) (lf 15906709713) (lf 15906709713))) (node (node (lf 8191210140077751713934) (lf 1008913530995081268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 6510288983) (lf 7305550241306580729868) (lf 6510288983) (lf 6510288983)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 918844280247222339) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 7527172396562072010796) (lf 4362592287) (lf 4362592287)) (node (lf 119311307448473) (lf 118756651761676) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 900812294652502150) (lf 3547567) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11745452171) (lf 810731501045317656) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7527172402059630149686) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709958095056) (lf 828740400520232974) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 29139004497941) (lf 702645109250031640) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 7896026204447548293148) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 698140415144149006) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257833) (lf 135251071254566) (lf 15638257833) (lf 15638257833))) (node (node (lf 119307280507029) (lf 810740302842593320) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639465) (lf 8265042151815214858270) (lf 3825639465) (lf 3825639465)) (node (lf 119311307415701) (lf 630578717843881992) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 891820483057057840) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 4630618117) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 123151745400899) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806208975238779568176) (lf 7822230230848925761582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810643) (lf 8707610877302113878028) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093899) (lf 3490125) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 963853888912998424) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 918839882334961728) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 8560181040999756775438) (lf 1892515) (lf 1892515))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 8265060165114212745244) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 936833944576983060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639370194860736556) (lf 130854232637496) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1286299) (lf 918841537910636588) (lf 1286299) (lf 1286299)) (node (lf 7084382990303170461848) (lf 7379481348182792060968) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 52232641372183) (lf 90169080578056) (lf 52232641372183) (lf 52232641372183)) (node (lf 958569) (lf 8781623057767711047736) (lf 958569) (lf 958569)))) (node (node (node (lf 1543577607) (lf 3440941) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061861) (lf 6420178589958019465240) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 8265042160611307880494) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 8707745985290935238668) (lf 6241755165) (lf 6241755165))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 6420223628153316507676) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013001) (lf 8265105225299742343240) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 9002749779680795328532) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615582834835) (lf 918823944650850332) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 16510050422) (lf 15101206733) (lf 15101206733)) (node (lf 1648378493627318318) (lf 127557845188696) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1302559) (lf 95668451000366) (lf 1302559) (lf 1302559)) (node (lf 1007667) (lf 7822320299542938452008) (lf 1007667) (lf 1007667)) (node (lf 135804653068487) (lf 1044909887320358920) (lf 135804653068487) (lf 135804653068487)) (lf 16376365244))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 7527046284777389129752) (lf 128104447402121) (lf 128104447402121)) (node (lf 47833655336967) (lf 7896071253637961613364) (lf 47833655336967) (lf 47833655336967)) (node (lf 6376054815) (lf 90169483231246) (lf 6376054815) (lf 6376054815))) (node (node (lf 5435924489) (lf 3195245) (lf 5435924489) (lf 5435924489)) (node (lf 35737416622125) (lf 7084333436405832597532) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 85221278351368) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 7969930271034297679894) (lf 7449927719) (lf 7449927719))) (node (node (lf 1253401) (lf 819741998096760862) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7527082316872943042590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 127553751547952) (lf 64327135043605) (lf 64327135043605)) (node (lf 15973843152) (lf 7969876235535350530084) (lf 15973843152) (lf 15973843152))) (node (node (lf 1368227) (lf 963870381587324982) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 9002650696090946486284) (lf 5973401625) (lf 5973401625)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 954873077803057219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 977398781112287384) (lf 135249326424076) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 7379517368183718068248) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 7822338321638029361206) (lf 57729259986953) (lf 57729259986953)) (node (lf 876645) (lf 972855590743572494) (lf 876645) (lf 876645))) (node (node (lf 83418980840614172431630340) (lf 783709902542848024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 864776895597117468) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 85221681004558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 13959299120) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094446217) (lf 1008898686447255592) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 954849988058923038) (lf 4362543129) (lf 4362543129)) (node (lf 134704470204565) (lf 7969624018563054534664) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 972891874627551280) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953567420) (lf 7379517380278345973806) (lf 12953567420) (lf 12953567420)) (node (lf 1827019) (lf 891789696731316236) (lf 1827019) (lf 1827019))) (node (node (lf 774704907278172292) (lf 3457359) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 954868679756595264) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990851) (lf 8781623034677966864398) (lf 1990851) (lf 1990851))) (node (node (lf 7822230220957683957892) (lf 774708756574732316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 8265105201110486532124) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644899552838074382) (lf 393243) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 114362363281476) (lf 15906726093) (lf 15906726093))) (node (node (lf 1286173) (lf 963864889196724268) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 7895990182247599030312) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038939215151126) (lf 107761266884616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 7969930296323065118788) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 711652309242986520) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 963865983540903982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101304989) (lf 7969930265536739541004) (lf 15101304989) (lf 15101304989))) (node (node (lf 86871016292486) (lf 3539291) (lf 86871016292486) (lf 86871016292486)) (node (lf 96218744414351) (lf 6420241642551826022428) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 8265105227498765598796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 90170020102166) (lf 16443613413) (lf 16443613413))) (node (node (lf 118209782161559) (lf 954848888547205148) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 7895981169550786134046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933395) (lf 882795697320525860) (lf 5704933395) (lf 5704933395)) (node (lf 1958119) (lf 135255768875116) (lf 1958119) (lf 1958119))) (node (node (lf 10551960982613777399822) (lf 1008901980485607470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 8265060171711282511912) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571222) (lf 8560172030501967134728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16510730430))) (node (node (node (lf 1677795335) (lf 3359035) (lf 1677795335) (lf 1677795335)) (node (lf 128105521160329) (lf 8264916047727113371672) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 7822338320538517733428) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321375) (lf 107761669537806) (lf 15101321375) (lf 15101321375))) (node (node (lf 1225023080049508360) (lf 3244399) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4362477615) (lf 7895990175650529263644) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 972862740790706184) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 101166076067876) (lf 16577798375) (lf 16577798375))) (node (node (lf 31337759301641) (lf 918821190502998046) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 7379517371482252951582) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974708232082422267924) (lf 891820488761327684) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662547) (lf 828753594659766310) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 7896017206044386557996) (lf 12953559213) (lf 12953559213)) (node (lf 5973385241) (lf 7231790286609372577804) (lf 5973385241) (lf 5973385241)) (lf 3260681)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 112163272900684) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 1008900880974069804) (lf 12819292335) (lf 12819292335)) (node (lf 761931) (lf 7969732107153134878732) (lf 761931) (lf 761931))) (node (node (lf 11476787339) (lf 3293511) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 7379562404179991855128) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 1008906378532208694) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892581) (lf 7674674275065304383502) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 864774695835664408) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 7527172387765978988572) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 972862741193359374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 16375513136) (lf 15906726059) (lf 15906726059))) (node (node (lf 972861642219094152) (lf 810742501865848876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974297) (lf 8265096195010743402526) (lf 101717107974297) (lf 101717107974297)) (node (lf 9002984002601856041108) (lf 639585917098639368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 7305793459875714990136) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 6346382606463792283672) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 1062926485121531916) (lf 1663131) (lf 1663131))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674252) (lf 7084261378811794538524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 8265096213702441074752) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 101165002326036) (lf 7852597349) (lf 7852597349))) (node (node (lf 47830836387863) (lf 783712101566103580) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 7084306415907579953182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465229) (lf 13154607172) (lf 5436465229) (lf 5436465229)) (node (lf 15906676909) (lf 135253084520516) (lf 15906676909) (lf 15906676909))) (node (node (lf 10478164998020038606860) (lf 1008913530458210348) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499755) (lf 7084369471799921393704) (lf 499755) (lf 499755)) (node (lf 119311441748119) (lf 127552476479496) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 9002983993249698086980) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 6715371531134182948888) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 7084369478396991160372) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810637) (lf 9002983962463372509196) (lf 1810637) (lf 1810637))) (node (node (lf 783713206178758790) (lf 3440993) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458746023) (lf 7379472334386467536924) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443753096) (lf 85221681618958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 107762206408726) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171532423) (lf 1008913529384468508) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 7379481342685233922078) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 1098968479434702884) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 6789149506826970382372) (lf 16040911023) (lf 16040911023))) (node (node (lf 855771350710796430) (lf 900818886352986164) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 8265105207707556298792) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 78074720927756) (lf 53332287348821) (lf 53332287348821)) (lf 794689))) (node (node (node (lf 79791760605869319544422404) (lf 3506491) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 7527055291976643887128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 1008905279020580916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 127552879132686) (lf 1843297) (lf 1843297))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 7527082315773431414812) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947084) (lf 1107970729612066824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 127554355527716) (lf 16040911047) (lf 16040911047))) (node (node (lf 48932092846101) (lf 954849988058832926) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 7379562407478526738462) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771155) (lf 936857584546742342) (lf 134704738771155) (lf 134704738771155)) (node (lf 1108019665060905138) (lf 7969876236634862157862) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 88255274414894044026257412) (lf 107215269249088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 7527091331768779194412) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509781) (lf 7231799293808627335180) (lf 123709622509781) (lf 123709622509781)) (lf 3375377))))))
set_option maxRecDepth 524288 in
private def p29045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1902896c6790fb544ae3bc83e4a25307bc11a44b38df212cc893c6d30e2d44961af8234a24710f40148454a23b111488e5121900e20aa856c29107c9224e85688928ad700a42b5511d808e447288fc1eb0de6088a839c6fb20e544762648466a2370b1c1105119913e170c110511791ce1c2a88ac4290cfa078a889d0391135170e46c88448b7f170c2df8640a223428c47345db859208822b5c43d0d9215ac22a45d98bb218d42ed504980e64122887c6030baf15642eb510d8eea1b7435d510b8ada1152884c6dd0b1a429a7f6c4451fd943ee1a790fa8de31bc42d884728ff323643fc51078326018c046436f8e06019c23f436d86da0f6c1b75105806e435a881c6d10e2d43ee0f590faa203171c23f50ff801200140b150fd800a059287dc6eb00b6088a23cc44708f143e613b84d3011d0d0e036847c86830d0c1ea8340a06f01cc81b50f78b8a11e287ac62d21e7108c3ec416b82d63afc0be8f2882d705ec0c08ec482cf05ac0088166a1e307b4020820e815f005c0578ff4a1df19542a8868ea1db0f4c3ed485191fa2142875c28705a543a63708216a1cf0d941b0827aa1cb161432050e3813202da11bc421084a08da870c41f06cd437e2a58aa0a1bb2ba486dc0a9165d23b644088ec83f707a401682a503f5436604c80d4a1af026405d50d58eea1e3a864c41b086d40260d890090c81047608e90c8a1a71c1411b50d181b20a2c04c82c0a19f0fdc866c41d086d1a4e1eb83dd086d1a46349862d0d2121c64828870a197111436e84690cba165c7e750c98cba3f3a863c2bb05860a2c05c41cb835e072a862c0990171430e0da81af017143062ad877ea17f026406b50bd83e20a2c01050bb80261aea85cc6f308e310fc23850b7887e017c23950b583de1c0435d50b3821216fc2b150b187b21902857c26b0e0201941194837906e42b648487f490c323fc43050ab8e160884854c88d11cd2176483885c9133226448387f2917f241445f50a7888a132c01e846692070e141cb8c848fd71fac4814453887a114a6fbc02d006a37da852c8352147241c44c50a1a142428c786823b1dfd428e12982471de5428677a8f1b04823c1284fc1e903f542760318088a13710f4360849b08a51dde3bb8640a1330a2404f80d4a12f425c07880e31cf5425e6ef80eb1c1942563c687cea127040c09850918852078a847c4e10c8e13ea846c1530cf6079a060c67d08521f6a05ec0bd000e0302845c54b01f13fbe2108feea11319e43cf87d8a10f06ac209813d03a942160d58415019e075a841c7890f0a1aea0f1c1b103c5420620e86750fb21bf41fd86550fa21c6c09c45038cea41fa27ec4fd0c3e140a83fc41d0fb541f633781ab027e074c83dc5b720f3232c416443b8cbe1f4209cc7cf0fa21dd436b86ba826704cc0048138887307b401d86df066609c410a409188760f4c21c408f8122001404747e7808e118a3f2c0030fce1f9283bc72109d9120603884809033241440c4481888e17443818480a0eb1b4c230507383de0d741368234a0d3014c07690691e2941c636181faa0d303b40278edb01da03bc78b80ed00a2012c8345057888e415a834c4471e0a1c1c834459388461f5a2c1c5830b261902837c77506c21e8a836c31107c941ae1848368a0d3416c82a84811e3612dc2e88f190f563c82833c44503da012401050658966416247ac90711e9348e6918640a0c7417c47450618dc20124232489591b2225282fc909106d41763ba87a2a0b712e482cc6f920a9415e2e384b708fd20fe022833902691fa63f4883e88f7111c23d5055888e11f2829c6ff20a31c1c1725049888e4122827d0251a2d080e1018020a08719ac3388c1e9053410c414504d8a62412e3f6882ea0931c1c23e504783de08da822c10302c522c64589043921a236a095c12b023a0082820c28905d1072632e81c8a07f19642cd503d888e120281dc3fb086d40c60d7903091e32434458480b91f2202a435c8ff11e11fc63f8886aa073242444950378e0e08d281ac8db1187243446148b7900e23723f6c7ed116d2136485884ca06721cc2dd48cb8fd6231a439c8cb11c621ca811c1af204540c61fc81caa05f225446c883ca05b197c28e4fd98cc23f62815c867120a2082814c1530345408e3319022a04f224c48488e8a04b06c40da80d6a047101c0e5502185120b9280fc3ad086140761d48fdca03707c40f983e4a0330a2415f5017880a1d243e9501580c2022c00380d6a027102c7f850118186403e3f6880501f1207e44288079216207a3f7c7ef100d40361d98f10a01708041fe82b8a01304240f15007864a2214432c90b10c94016224844b0c81400e1828324a003178c2aa85749fff15542db4ffd86523fe27fdc3091ff30a241fe83e49fef0ffc0908fce9feb072c0e383ff02693fce206840b186d3fc618283529fdf06c40a881e29fdb1b7423348e5906a2236483884081bb031c73940db81b6003c06e485b8fe222323f1c7f110b51a763f188e50d393fae1d2808102aa068a42bc8fd10ad215648688549fd3040c01041e5836207927f3c5590b393f9603080d69fc7220c7f0c90d105120c647188309fbf0e9c7eec3f508613f6e1fe82ba9fb306bc05a840303953f5e3f788249fab06a405281bf1fa703e47e8c81f121620020e4c1af024607227e7c1af0391) (ReplayFast.packedGroup 6 0xec10751b9a0be0dec0fe51b7a0be07f28dac0670982022a41dc067227d202e405883aa36700f4266808a978b0dcc1b68349178946c609083ff0cc23f3a8d7c0350d861c2c474903920be114c84f84ef052e44128b2c03508aa07f42b29164a1531bac854486f8dd60934110451f90de0d4a28dc51b0c62147a8c5c88d235a447c00b918a9ee31bcc02f82c90a423dc28d6c6f300be46ae44686f10441458e1708701208d3dbe1708f6ea157458c855458b8dd223a447390392146426c29f84708b03162c2c0515380ba454a8d0c3a308611c7e38f91a0a3530c2419d51a7862243028a1c2910d75444e8899142a34b165c23451a38e46468604d8294a33f090c46a519d89e6426a8cdc42307c9466641283b6a32f19543e5513780b644da8cac4030399464e01b8086a32319442cd508180ae4202854d0a92235463e214918d8cfa07928c5c34502d142ae01790aaa3131b2422a5187828211ca8c2c6c11209460e1638220a30300f48bfc6d308c945f621281dea2f70fe47e750e5869243928bcc56d228145de1378065011545d68898472812b19dc0f0402b81fe00ac04a87e49fdb165c7f6517380ce11ea7eac0671fa945ae73780e51c01458e813910ca15342a48865141a21a1b0401988e92072115289cc6e908e1446e02b82c70dd60882886c6c10e15439685c90d38b86447a855c4f521353dc67b890b8a11f1b642325081a2e61bcc1638f70a0e319dc0f250138cae071a7b8c8a1108e08827b7c70104653db67b68f71090a3dba7b6c499091a3db27fac70708fd3f5637c847e82eb05d489c490da00a4392485c1af1fe9241e1f98fd4920b1bac85548fd8d7a458a471c6ed21a50b0e22282c291b3014488d469980b61a6246bc44522190d3e02f834e91ab017c8a048d383d241c2468d0810a05233e29e908e837b06a40de41d1835607420ebc1ab03ad07e60f481f883ff07a40ff41fd83d207f20dfc1a9037d07060d481c0837306a40dc41bb835206ea22bc43d08ad22be1ba901283b306ac0ec41d5835607520e9c1ab03a508760f5821c88e710fc239422183d6088210fc1eb043d223e24f916a8203223c0804875911e21d2419c88f1065209e44788269037223c40d488191c622ba3fdc8810ff5227e46c889e90272364409409791fa025a456c8fd1159201647e8804914b24144524867920a219a424c905109121e648588788fc3242c3f048a9921622a243dc90d10f521b6486886c8007241c001462b91ae18aa43fc8d30c5521f646a862a90f7233c315487991a218aa1e8c87f07a1202643d83d08ffb21f41e847e190f20f42080c8090201025e3fe809680071f8400151738de6017c2918470a27b06bc89e51718dfe11e28a1c0592285447e02f911e86df111c1b74343888e0d0a11bc1ef046d43a60f690e883f71b1c0fd50b3889642ca85cc05f217137de0188df6a11b06c48465077889241da842c67121091f9e22287e6a0eb111483a505780e2415a085c1b302150a560f88294846707bc119423183de08c2276c44909d907160d781c4838f06bc0e341cd835e073210bc1ed042d08560f68214842307b4108421383da084a117c1ef045d118e222846288d31114234447f888e11fa189c1f30625158e2258562841f07b410741e1836207820f3c1b103cd077e0d881de88cb11142324461888a11822e8c7030ba141ce0379072a113108c8445061888a418280bc65f202d0b0e2878464857b0af41eb82c2a2df12d482a516d80ce40f2885c49f221545ae019910aa2d304bc00b80b6a157091c855516780ce44be37f9054a15f12fc22385c506dd3fee36c912e904b107c7fd42df904a0f44471887e846b09ac03281ef215e1c0416c82df0469459618a8134908f2204423516384ba1c2a89bc24b226d08d611a835986b20f928afc06122bd42ae0f582c921554586854870a918f18ac46385b6a2bf021c8aec00701b1456e888870a815f1984057512583de449287bc70321ed456646e88bd921622f2885c43d0d82442a8abc81f085d454e21f915286bf1c141af905ca1cb1ddc32081090ac516562ca90e488ab10f422a422383d6088a89bc1eb0dd644da88cc40107c9434e0f59143059a44621b2c06f03de0d948695155804a05f403f51538b5211ca2edc1eb0bb5454631588c7918e2414469514f813a19028a6c06d2079452e36086e70e1545261fa8436a24b1c1489248ed91da1fea88ec1972239172e2e785caa20301c488045818b0219022e8c44700e2174423f49098df211f6223806708f923be48488ee91ff00f404548f791fe23da87cc19d21f144d615186c509ee44d28a3c01701bd45160cc911d8072023247dc751108e220447d48778da621da47cc6750d1d21de2c7911c9023243443b83d08fef204447c87f6a23707ac122911a8e9f1c64423888111f61d3a8a1c6ed0a5a11c28a0c349223d44fe22386f9098211f281bc1ef206d168e0c5808c8b3f167c31785a288cf1114233513d8cba071a42ec0370115210642e8840a277105c1b383d50861449e37d826f099a449a89cc0330ada03fc22a814911222036483880c8d331a6434a91378692088a897c445008644ba89ac7190e5944ce3be83e4a2031be422384bd220144c635686af00411bc616280d8869f10fc1a786f1223e170e2e1889ea25f144c23245cb8b96)) (q (ReplayFast.packedGroup 6 0x4ccc6bb53478b1a11829a2c35d05054d0e02f8904a43f094c90f534180a611ca99fc445088e136a99ec6c10d86359c0248d52a677082c15c53398db2130c99bc50d08c90606124818100fd24ce4c380a5126544c60d981b5226148e691c81faa66b2b7c0538c0ea66712dc8975331a04a3432996c8e503f534868128d20a47320f43fc92389ac7346c9968d62a65f06d40d8932d85c2037a6aac8f3112a114a42fd05f10bd34c60d981b102de05ec0b88d551a620d740b1532b8df608ca994c63907be1f6a4d6c0a713594c9e1299325a3a6234a991c13f03a5425632d8401212948a6383807324514c8605581bea63f08941d28280a49714f432380ab037e492c986531d8db21b5c2cc531b90e2221a98cc7210c814c5e0f881ef05c54c563249266a627408c01f92dc82b305640af8020a6231564300859aa61f0ce47fb4517888a112428b530d8c8e4a72985c73d0e661aea984c7870f161aea983c2fb00f203f2982c4210cf605840f153038d561a7c3c753018a621fb446452ff8cf6054c0f1415d884205740ef52fd8e821472157c64925f50aae15783bf05554bee1f980a5037d4be611282e6a5ef1c7427652f58aaa17942ba52f3a436190296ec66325b94bbe1f582ef25dd4bc633184070f9d4a9e33192a69fef1b7c10b42eb8cc63fda173c2eb07ba0b9a962c3ff25894bbe14382aca547100495152ed8aaa21ea975c22506d94ba63ad92e2a5cf195c34752e58cae23e2964c79f259131861c5838118c14b8e21387daa5c3195c7fb52df8caa23e296ec4071f9d4b6e20390230a2210ea96cc8ad105d076618281d8a5af106417252d587f64332085c56102154b4e1d68090a5a3106480f52cf87f6422a966c3fb0fa14b2e035822ea593055c1b552898c1a4a22963c67920fd4b1609081c48fc70b4c3f18532a5871dec2b152c186ba01bc82252bf87f2433295ec6db042120c64188858a57702a427f52b98a9e194c47c524d8ca2493295bc3cb06454ad611282e4a5670c141bd8322a5630fe421a52af883a10d2956c2110dbe1b6c3e952ab87f64aa63a0843aa54f101c3e852a5880e0722951c7270fa14a86156832510ce213a94fc3c506494a7627084fea537164430b52998456438294bc7970f3a4a5639f87350d754a4e1d0843087530ea40485273880a49ca948c6d908cd4a3e19287f111810766209866f028a1e4c0ec8353251b21c4416528b8dba1192944c67524a14a1e3ad842705ca01ac17452858cea1a32941c82711814a061fb8436a4ff080419e527d87ee498293dc5590ba949e610d8350a4ef049c19f527580d60082939c65524e31d0c3e8524984e24922937d04b0a6549b620b8436a4d719dc7f752698e0611e2933c10f037949961f082baa4c704b47e75261883210da92fc57f0c81497631a868ca4b705041a95259860a2042926c6732499495e92584faa4ab04540e052538c1a4946328868ca49f492c0e0524d8bfe1a3245cc6fb04611f8e3f188b8a49722b4411524980760232923c6df0421491627686409fbb201c40b439b882e0e6c7ee5243808a083a920c7ed0a6148fe36a8210a3e3195c81851a180e211ea845c41723413f5605480c705e2075c8458eeb900a20ba44cc04f00a2014c77547fd80a21254379807f113211ca272c6cd23e10d3601d8212853b093c8f84299828613040ab808c828713047ea409783d210fc3fa87f320be2234851909f223e11c4239829d05320d341a581430ffa1f942728096a47701ac91d4fe980d23fa291ec6f3044144663c7830922311c8e39183e4a2c701ac8b151478b2220fa0b6c069228e05b291dc2e101b148e6834807ea46f10a433e87d8a46b01b4897510b804a4554449910aa31315bc8c452338dc2130c1614f6f80d63dba918c0250942475a917c0410425170637085c090e721cc2db5205808a48128b2c6cd22c948b60028214a4571de418952298dc201248e3522780de0d748945225808a1b7c19c8214a44723142d952218086118a90fc6c323e14876370804908d1486e04e90768e471c8c14a5219805201fa90bc6b10d421e3a2e0c04908cd16f62e085bd0c81045e08b81fca42b12bc161521391d24432905c6c12415456e373852122b548463668453213e13bc14b90d6a41f1b4c26282c2a41b01248e44fed808e3fb2161c0430585482e22a84532413192c2aa920789fe22b443e51c984d247222edc6ef0bb5481613986d524070cc410a520180e24162405c6cd08a512e637c84b889cf139c39241179016045a8ffc56d239547f636984c90e2d12f632a87d0897312e41a1432f8df212f438b42b3865e0aca8fdc065010d47e6032808ca3ef457404451f5891e1c2a84ec1932139456e8ad8470a3ab475422951f380c202648d651f1805a0a7c84f51ef80660c6c0fe510789a600ec13a9106a3db016c1a48222a3d7171c8b951e98dbe08528f3c3fd203147960a790bca3c7018c0c8808ca3c309d401d80652391477e36a8212a3a7417c8e951dd8e0e45ba8edc0350d9a475c18d91d9912e1fa40fe51d78ada11528ead03923a723a438551d184a6127c8e542b38566083a8e7c6eb235d47362d4848d08e5472e366909f205e11528e4c6fb0daa471e8948233042a209410951c58dc208528e1c3dd057d470601e84c7011546fe3708212a37b018c0c88086a377) (ReplayFast.packedGroup 6 0x343231fc63f1a912ebe01a8bae863f462418f91d889b3120c31f81651a9633ac68f935919de33cc67c8ced00be13649b6876319e2461467d44d982ca347c31f8cf926b2352c26c86d90086144c9a484689a3f4dc46a54ceb9a9633ac0329355006e3562675c4830c7e05946ae8d4b035e4d646798cf90dd2347c9b685111ab233c405e8041221a0a5c67588e920be347268fccf919e61ba40f784831aba352c0d981af036a136467a84450db2010c289802108d202fc025806b0b1e0a5c15b8ce319ca33ac29180311b05347601a86cd213d34663a280b89a1b34349ac4d15835e06d415b80b69a1f01ac85f4ce1802a42ea5d7c453205e427a0b2c1650c7f4dfc6a541a78d9a47ba0b2c0751a964d640b284831ff635bc0d3849709464d2c6bb8d0d000a35ec8288d14834f05949ac8d4b09063fec6b78d7d093a36149bb8005034d162e0f68041004105960b28d48834f039c6904165a6b201d46a581af036a0594223858b0c7e008c0148027004a4d9c9c481a7017e344c15b8efa8c7f162c9ac863f1a1e2ebc9ac81650b1618fc687844719c24d9c0218d1899c34d640b2858b0c7e343c6a581b3036a34648338d131df6361c6b58d650d86338268cd0251ace34560738d189a271b6490a4d0f9a964e2400290c28c7f162c0b293591a9618fc002806d26ee347a31fc58b0c7e2ebe5d78cdf204a347266fc7631a952ebe6a587631ad518fe66f86c10b1605949ac80751aba0f8c1ef82e50c7e35846b58d7100a2343401f80411a5209f48858d6d096e41449c08bae9a1b4ddc6a5463fa04a039c68a863f19c301444824cdf8b160594223935900e64d9c01f8d3901ce4cc4686844726ce010438380730d823574073863f1a1e1b9c47488eb2282417c3fc856d19be01fc8128ce09a1b111c9b38041007e01cc9978d0d1a26347e6b58d1d81ce3472689cd5d1a9606bc2889333017a0a5c689804d01ce442c6b64d139a2647fc68f4d0d9a52039c6864d0fa29618fa670c04d20ae347231fc63f0c7218cc31e934c99bf34c43f4c11303f9162e2c5800501e603a4827458b8b164d6466f8d4b035e06d407980b70fd240bc6704cdfa1864d622c5c165088e4d6403a8d4b035e06d40118029004e00949b381a70db2144c7fd8469017e12c415b8d5b26fa34920d3cd571a5a1b6c9bc82b7042e0cc41404165a6b201d46a58cdf034e05940118029004e00942c585391a1e144c69f4d0f835e06d405f82b71aae349436c8ffb08d2163c26e458b9a9606bc0da9389017e0adc77d8d571a4a1b6423493390b2e357c6ad41659aba352c0d781b502ca03cc05c9377016e343c14b82b7112e162c77d4d0f89de4e0c9c441659a963574002803f1a1e348c277816520724e0c07993889a1f010401f80051aba0a5c0b2905f11a634d20b2cd53036606c43fa889b00fe039c0b78d430dd211cc2d2902502ca34340b88d0e9aa706d40d8805300a201346b14d23835e02f20d3c1a71ad1338627785110a2635ac84d8d668fd335746a58297056e234c6a941a780a6352c0d781b5270e35746a581af036a069c05c9377016e13bc2898d6b052e0adc6b3909b1aa6225c2c5c7e911a5069e3748ce1014635740d381af0086010499e8d671aa6162c05e829711a620d441e90a3112a11c4239845309c219b429f920a8b17010c6b386e91aba352c2888d6b0b16443266fd3591a96337c6b48d7100a635640118d229ab306bc0da936f0171348e3748ce1014635746a581a7035e010c020933d1ace354c8ad8d6b0a2202f414b88d3106a20f4851889508e211cc29485252415337e6a5863f0c7218cc31e80e701e6356466f8d231b0e4e149bb4d8391a642942384cdf8dd235746a581af19be4e2486180bd0046010c02082971aae1b0c9924cdf8dd2014c0518d5d034e06c4014914b0d8223a447390392146114c238847309de14a429290c32416001485f8cde9ab335746a581af1b0635fc288937726da02f401180411aee0a5c6ac914b20c6234a9c4c5110a2635e29c3c0230052009c6b38d530a260adc05f5385800a40929c1c6c108a5236637988d89adf35bc2518d66a7030b3468b4d5d9a9608e49bf9383270235746b782591aa5357612f82511ab94e0e9bf937104724d646778cf926f2094c6755381a6b24de60209378a6ff0f7c31c87610fb54df62cb8d5f8f6a357a9bdc18b010d4de636d82b704254dde28890c2a6eb18e43ee5371a6e24dce01b9358a6e306bc0da935921864dbe3a280b69127224c8aa41178d960c7c08b432f84e60cba9a3c6dd268d4db6021850f21854dae1f183d9035e06d405c80bd00820aea9b4c48b08e14d9e0d981b503de01cc0105365806e02e29b1c6110c0e11e2898d13120a94d8635e824d0e154d7e442842ea6bb10bc47ec851111123b647688fc89e313c443d535b82f216a43fe5359a6aa34e468080e301da34440308ce8a6ab34e468080e326ad139601a86cd26aa13929abd0251a214cde36c803d098e4cda9aad02f08a54d4e90f86c323a54d46247849b1aed2e9e0538ba6a69f12d491a534da04a348a9a3c4c3268d4c3e022930e9af7120c897934d0952128c24b8d7aa69b33cc2448cf0a6974d2c25184a71af14d2e67a849b19e14d262c687af19f941461f183df036a06c406f90510685415e026804f1a3e415c6874d7b9af6))) (q (q (ReplayFast.packedGroup 6 0x499617b82fd17dd498e64f80cb1879474620691d0a4971c543b55057881e415a91ec06b225148e60e58fcf007e435a915c75b018148566248bcd05ea39cc5e68c49191a4b2c905c21b05ea3c128ffc4f71d2147d638a8772a3df39bc73f82590482366c8798e70a3b3425c7028f1701ca39ca8ebd09921b2402a8e8c40b187947360778e04a397338435d801b01b146fe21390409ffb036c21382891ffa4a1c85f51a5861a0f928c4cb3519ce33528c2c6a30d3e1e8a8c1c86b1071460606d9180a1630ff485851819ce645e68bc8c5901922da28bcc0c701962e6a8bac1e303ca01a406c469d87fa109c3ad828920424a1c15d83290d3a4dd47fc516d9fc610ba8b2c06121a145860218468a2b7005c0b4513185fe0bdc5dc511b8ef61aea885c81b119943de6d990f31e09135626f916d09a943ce032822e9ffb0a241fe802b1ffa0ae2874c09f052942ee064867103ad42c615d832907c942ae3a590a98cfa10a43ee50a78f2e1aea84dc0cb0a7e03ea83dc225010a0a02838c53f2539419e14684e6a0c719bc0eb475d8eba139a82bc0c903ad4146441842ea09f1d2c060502f81960b4a6a9c3ff1aa53fd60a2866f03a922063aa876a89ff0ab427f888110a53f56169885511053bae1fe8eea9ee314fc6c24eeb841a361e14482ba9b0b02a498347558eaa1d6435d4d83882a3f52691cd1f1a45348632f8d2086af12241ab4d7f8dd64d826bec3f32495060602881809af700b491c4d79893e442a6bbc03523a135c637491f49adf126c8554237893642a2057c007015d01ce03982369adb014c9b44d6b88464b226b4c53d2619359e33793229acb197c97e4d6387e2499a6b0c3fd24fd357e01a91ca9abb00cc8eb41ad80ae460a080c1ad0201345e1f98d16856b019c15a480b806a202a6adc05f247915ae250856a9ab300cc8c44d57831a4b026a9c65d24c5352e32a9284856701041594d47848e446a69ac44721ed34ce20d90708ea314b437682cb0e321d420e4c3f903911f0e36d87c2971b0cb45c64a118dba2842698c44726cd34be02491be897b0fec25e4d2d899a4602694c0731fe9349602490e89a4719f406092371fde1bf43d14d218a1a141485887d09a3f106c97f4d1ba56e0a9a68bc64f2641345632791572641344e33b860d0d1934368308ffb0571341e0e59313017508a6114806104f933fe11290e099fb19d48794cfb8ca6153c3454cf987d60bf42174cf78c9a4bea673c64f19cd33d61138759204133ce83d81d499e3075c77580fa99df19bc09f81d48c571384325862a99db0544210836699d70f841ea82010575300e17282e9013249d21b2c3fd24ca0cf205ac41d016a32b432a841d08522dfc2138c3f194e421441787ed100a19c406d80b5195a19d40638423190a0f4c346868f0a724ae465284e10a66338c60180f9059239c41b28e67028a04f46558607153d300e05180a703962c4a05acc03085210745bf8409084e30fc063866b03ae20bc3f68805105622a433f83d301b6329c05a854519d6154c73d4ceb8cc2072a601c429083a2dfc2048427187e031c33581d71056201c33f83d316260abc60180db194e151473d85530e931d2421d4ce7814e06fa05ac0a3195a30fc653854501f20bc460180b5194a154c270930d0a661c9c3a5876e99cb109c3ad87d699c719c43ec87d508121d2c93781d699bf0f2c2058cdf085d0f4620582ef050e10bc1e88cdf868e0b3a3e2c42903bd1f0e02082b7042d1a76132912486af00a436086e906ae01fc3fa87f32072428c22a85e326810d5e37480290d8217dc2f7917508a90d561ab83c506a908de383903d0cf608dc0f143cf8f861f1434e43cd879e0f3443e43c187860f0443e4baf8cda155498085b4971b0414915486f80a221ba15ac4bb10b9084e36d82b50425285681c905f22c9284602391a491c713344844847806a1b3422a458b80c6040c0c5816889b33a1c744823f1b3d0d3e0d981b50b1505968b082208057059468f802b19ea33bc1a780eb19c500ae6a5834f07c60f7c015876305d100ae6a58767108e07bc26c81651a3e0d3c671802b19ee33bc9ac8d5d1a9633e466f8cfb05961b9c4718cf3088e4d9c689803f19e2339424f917891c706cc0da846b092614b44e88c4d0042010c26d484782ca347c1a78ce3005633dc6ae8d4b19da015c4238cf3142233e424988e30ec633ea508c7671a95211e676935919de344c3b18cf119f617543b38cf88bab1b0424f890489b34d646a5800526ed0d3e9ac8d4b204a00149bb81651a3e40940368cf3005633dc0348ce700d633b437986390c7a17540258cef1aba33d42468f71239a0d3c67d88a119fe211c37e911f068a41743d88cfc863f1b3401a831e805713640158067097e4dcc898463f8112022c0ce827a89b30594674402b82ca33a431f84d91a964dcc675802b26aa3fec5c68d431a8e28442919356942306cc0da8a11142a00825c6d3511afe12246bc402b99d618fc26c8061171a00ac6bf80eb1a3500ae0308d111aba136431f8ceb171a0194031804b26e6352c0d781b500564d640758ffb016e02e468a8d79052e13bc77d86c1175d00ae21f8d5d1a9612242478d791aca34cc36c90a71ff607ac88d858f1a0e210c0158d2e971b0f7c03283e300c20b8c0d88d691ad6345c2478523189a031c5c64ceba6e6) (ReplayFast.packedGroup 6 0x5541b2d00b024906d6213812482ab0c241b281552531049696a9131036a049478883ab25f9498e91b80c10cfa1bf445c41b5a5aa44c478881b524174bf45e68399155106d696a91311e2206d421083ab18922e24063934c836b06d41d59180836b44c45e68c49191a06d49055131a2622f3417a8c48a1630ff485882bb0c660ccc3e94d6187fa1d2495387cd0666431a194c3fd065235828f2c38307322a728c6c67b02be079a8b2c0a70375426640e8fe1213143de0658cbaa13342ec65d4f2f87fa464c99d80869ac30ac41f24d199a320ae269cc1e300d20792218c087232600e40e2430b85923d620aed09921b20afa092c12507fa10c46248a0d179a0bd47888d39036a0c241f2830b06d61c14119806b02ba39cc0638b8886173c440da830900de08cc37d8f1b04ae098477a8db3041647948c641b5843208c487b86fb04c23c6a092c3fd086231245048a0d024a080413c827b1e5e3234184836906ce358419d86f70616018c3ba86d10072008435d81b526e53cbe1fe843118920494100827b04f2459455483851e223c1c16382c91cea3cbc3b0871500c242348ebc037011145961fe843118920494100827b04f228340418081010a32b48b28b8923ae031c7398e711cea0b241a48e831cce1d841859262a2cb312497f8cc1028632ec065854308da39e47a0876722c904961fe8431141a2f3417a920b1e2234e47828c8d04920c241b38db300c646340a78124a71f43fc03180869b6336c412a82491de536c66d8823d1b5d4e36436881ca31b0ff40318087041646329c5c06302d14e261c28aa8a6d300dc15c4365904a4d5c0da802b26b2008439380b326d504961fe83e526d2049485e420d841a0d929c3c22d05c94e160329128a6df38ec6e680e11d2d4cce00780b89ff310947fc4eeb8e7e3baa7ffc5e51ffd49d63a582d2a4c742f415d523d80f617f40c451ef8a8603ea8c6c039067546068c0839306fe2f1a8c0ca9d06fa2992675d32326650c2e185810306751cc6060918d0e96030c1694227844e1c3c67582e68e5f455c0dc46978e621a5c39750dd877e10ba846c2010579415e39382aca08719e43d14ffd8192403a675d10505010eae17583aa86970d2c31281d699c3448467348b9a00a04e23b8c0a71fa50eae1d5839f19d6409420f83090eb648ac67292e30f2e1e74316863908024aa43e8901b07ca02f4399873d26160a3c67089bb12be261451880d7014a03246ef43ab8ee222e41d58ffd253a0dcc3ad922b25c6499c3169389110622147f088071152410c1f58401255242543e8918920ae4e1c39380a90c9641c459948b98ee20eac1b991d1226222e49c48885100e100484a92a9017a4e1c86e8e0491731dc41d583fd226247441b9874325521f34199908d23022b545888af926de086c06d91ef117239c28c0c3ed085e220c4428fe1100e339c82b4ceb8ee20c249c58ceb080248f48c0517981b645e482b80a71bbd48f621181b102a203041f287c523971d4c8744ceb8ee20c241fe874325521f443e68ceb0f0e1e2c8e586330c5a0ff421190f50fb6406c3a990a726660e544cc51cb83620544676842107ca0dac382828d19c208ca3b8d2630ee22c4420083ed0eb6030495492672396448493a4771a4c6402c20092a924561d6c67292e30c5a19e43e787870f461c1437b923d253a0a043b89287810a154a91ec40b070202f49c48e0711063f8482180a920ad402e144922b0eb648f4943900b237d498e9c593851622100495483ed2396326c41180a7100a498a9c5d13124ca0ff49548ceaa70b0e049c24ceb880208043a190c719d6049419d5385a3a24e149bfd333271203043a58401212a4aa49bf5389885e33e41f68ae8a6ff220c4428855100e4e1c57c8b3326fe2ba29c3c3ed2312339c67b8c1aa70b4ccc846c3fd036210a4060923720361d4c3ab87430f9a1e1c3c5908ca7030fb4673537f850e40ba9bec19503c53ff63ad869d26fa46fc3938ffca6fb1094144875b250e42a48929020a603103c85d504396b2410c980537783e64ada91ec289084e1d6c672923d0e0a40829bacd3910494dce14683e4869706ac7f08855069620429b8c06101154dbe56580c715f14db621480c323194da61fe83e50676082c85e500fa01e20ba313d36908da189c2dd53698a864d9e236853084c701f43848262a6c310540eb535783660c2c7fc40d181a603429a8c5c90c29418e063841520c54d3606d8e72a6974bbc9a4c85110454cf606d8e74a667036c8bc8e74a3972c446738c9aa11b1e8c8e5908ca663431c00290d0a65f079404c9174a4c730f49318c9f19360bdc29f80f8a64b19f47f7412983ca027c8ba411b823604a40105057972a334c3389056a4eb2df464f867116fa49d40eb5323872e0e0454e507b8e2a41ea28dc4590a354c8653b930d872e381a812c3090eb6109c1448ff9237e4a1c8125057972a415c669530196b2415c60f52fd872a0e5c532500ba17e402a965c397150d13a62749174a59305040c252c184360df47bb43e387c20f5c1f1914281a30344010500983c640240b4430d861a1dfa4ddc9bb137e1aea95bc30b00410d2e167834b03a1429e3ce90a689bb1354002803d207a137294ec2ff05fa2eaa93fc7ef111548f6172923d05d1450e80d914307c949d664f80c916f9499e207840b16f9)) (q (ReplayFast.packedGroup 6 0x4962964c5ef25914efe1f881a910c621a44088fd70c42358a9dec10f07e206a484683210c422022846c3f1021e42346b1510f8f3e443a9ddc74307561f329a8d3bb26a231c29ddc38b06f632329dcc31106d14ede112841f20414ed67038f2701e23c429d9c56d1aed4ec600b800901714ebe1bc83208e9310143a453ad813e0afa9d5c113166920360f681ef04f5052e41a880d02954ea6270853f0a65410e08a9042a74f04cc0888ebea74b0fdc9c9501f8836407a9d1c7410f954d267f09348a7431d6c1724d65888a112499d8d64a3eb15348fa539f8192359a82bc84d20ad4e763279070a73740ac0dc5181a03646029ccc0db1bbd4e561c58cf8a727105c949537f8f060c929a8c38118c94d361c5842e82c310840b0480990ce20229a4c88319f128965128820a2d300fc8b45321861e33fa8e5c40b19f10b6e16d91caa62f0e84048513b82a244ea16ac6d504290b4616a83c705a14b8e36a82bc8a37153428d48af915e4c6c217528d87e2193408a81bca41700e40974ff588263fd28e2c285057d42b602491c4a11b2084433832086fb05143378353251a07521bbc37718ca0e1c646437786ee0df46385043a0560c92504c0090022021a1d5c2bf05760cb602091e8844f006400580b8824b049420083ab0cc60cb4113841f061206bc1f2828f26ea341a34ec44b088a16621d5c32d203a089c2008125255202f484683ab073a4c5c70243ab824a0cb411383ab08024aa484680bd212a407420f83092692482c67f82251c0a0da4990842d197e17dc9a88e0e87570cb480e83ab024a089c1cf90431412283420f830908024aa405e93491a021eec85687b30f52384470a869d1c2d0cd620083350869089e196922b044d1a7637b9308844f0cb4213869d269a4c8c1139023080204943ad92e30fae4254954862d0cf242349a487cf0c2a41741db870f2725410e60680a51639089e9bf939508020cb4092875b19ca0cd497892a925c61e1c1139042a72f03a46d95395a69a1a74092931706ca0edc78853939c224e463dc8e0ea03b106481d469d85d640741d58b890d3a2c729c4c7bb1c211a760928c0d191a4dd465a869d1a2d4dfe09280bd26eb10049545199a0364662687c2e91a1e0b929b9c00f000a02ea99dc01b001a02da31dc4010f1a196c3e9451d8cb2147431d85a0a6474c8c99d471f87fe048438f92c4a69b0fd4930832ca6474c8c9c45349817a4234703533ba646323280ec32d08324072999c40b085d4c1e4029306a6432aa417e8a76a62f4a74986d30d18193f9617282e7051e3f92358c6b10d521e8a81fc6010ab2116481f530d85f62f3297ec1f103de0b9296cc0d7262d4b2e1d3806f05c5436e20990ba874f0ba4171870122510cb62008125065a0e9c86d92a9066a42347025265800a036292dc41d229148be33e9174a1b7100419a92a90179423686d8ae9014e306a1d3d08d074e462266ec5f719b9466633181af254e498c38d80c0a303197c21d873724c5436e05290da9fbb1e4c92d42cf9fc221540e882cf027608641b34ceb905a289640c81848e63289451480208e3f332c917833a865b1cc4953866307fe06bc3998fdd23020eac39883ff25e24a9c09281af25ba408c196871f07ca108c67551818e624a9c39983ff25521c9c84a8663230206bc0928a091892303465f8cb524c6192c0548b891976421496c907099970cec36f833e91fb14fc2a48cca855b23f41565189a4ca462462451818e620ffc9574731824a1cc4200918123322c741d58a4b15d2485405e8b2f01524c3290ac65f2429462617b82f1181946068c4919908021cc484a87cd0f9e1c9c32f9181259548563a087d2a313466409284010e621f3c32f80bd242946061f980a505e20a1c8c09179a6920ab287bc37f085d058e03481629e5f01840434731824a46643988b1d15f20eac932840d14960e5c9bf47318f1a10048cc8125255202f490a92cb07e6029417882872302462441188071fc221544288885055a1c9c87b83ab081a3cbc211873122f143de20087d10c860bc49548cb521ee241c29f8cbaa597049405e8c0d18360eac0539320a42b04946248bef075602949658e06a1b3436400290e2a3cb1e8c85441618cf605840f3519987ea4aba8c4c84b103a0fcc0529181055a1c9c21d518187e633dc8c450b1a6920a9a84cc6d70da21da2846d08d05e20bd45d5508d97720bec5f74fdd8852406c9314d618cfa4012146c53f0403032c07c41258e864a9c3a18d610e860ff43a481250f161e1c10083fd211a0aec86381f1051a003401b93090e1e09f485a876a9e5f4c8c8e8842e9ac30ff43e64cf38f261554412c66f19e51a76209909883ff3f740c441558c9a0552092c1ff0d3a049496a88250e4e00ac8cc482583fe0a2434e812525aa42c420f83b6866b4b7419a92f088eb464c01b933283ff1d0c1fe87cd25aa44c4092869d1e3a0ff414b8315066a0ccc75e82bb1dea0af401881f1051a1b1c0ff8835107a428c44a8d610f1a003401b8043261236cc78986e524623c6430c86150906169423a93411e291a763a192d5075604941cf869d189243dc90a4365a30247945e641b58c9a0fb40aac1110379049696a8125036a05547978365104a4dd469e8ce904b64bf45e64f2f85123cbc94cc06100ca0b8a0aac1b5024a4b541d58a0d1412) (ReplayFast.packedGroup 6 0x387a6f0c0650076099c0454d059a0a00f47044d0580ca022430684631c11269e01e80890c1a118a459c06522c60b8406d926b23ed138e2a780bd0eca1d8c2a889a71bc238f47128e3f09c6125c25184a91c6e38d471d86ff225e11e42ff800508c5138e682874b09c638dc37f912f08f2003c83b94430f7238ea271c24d0dd601446bf88e7111a088c85188e90d7a059429c843f21723da4336841111de1af406588b3050e1f8c27084e30e5137864d3854f017a1d943b185510a721d2c6f0843f00a65114a24825f0dd2039c7098e030d7a35fc0b288e705e2428c60888b31ed151262a78765288f02f47085445892e3842a21c6890b7937ae36e8fe69bc3153c05e855101ce382c91a8dde934f153c05e85512092382c2a780bd1c0a15442a787630eca02f46f58e11092e1ba4029843f0a721d2c07389a71c261af438588e7214644e49a088b305fa0bc46ef855105c2024461f49a79c26039c24b86e900a610fc3a586bd0e16239c8519139268222cc6f082651ede377a459c66d0e16239c4d38c0f15be0f3c270864f275206a44598807115221e48b284fb0aaa45026f0c2fd05420bc46f0916305c23dbc1d08c3e9bd708e47b794431bd6039c71e544384be3812a20c54f017a3632a1fd15b22e950f637a870104f911c624284f30d8a11c400084528df31be438b41658dd60592a1dc111144a0552a1cc7450edd50de33b841b03c550d601486c508a920de1508251106d0cb6199832c8b47018c01c85a28b9f173c934543380be0b242ed884190820c02a18d43111e542de03080889ed31bcc85b4d5589ee00bc6aa91349ecf3d9c2438f68a863225422b542f807245daa16c8b70d0950ae1fd87cc9fcf19442ff8fe6a4ef0c241cf9276a6431be423c44e78e6e139a916c0cf24dd44a61f881bc846308c4117869f245908461078211000a1a7c894513b874644ea47ec54b11f945963279164a0f70e9483d435780a60d5a11bc247046d02be0d780aea62b0e94990475d85221d72689c6511a2521661f89314812f017c04b43d190b20f428c5c0692315484601a921098074bf46014d1b87de346a5e2c13b178905d621e81749a2b0fcc68a4f9d965a177c595420d8da20832165c2cb1f3a3de2a11c5f1158d502e68b8bfa88d31b7423453e9881e33ba9b0c0c726c14e5e9f4940b1b3603b46ef536fa6de3696a158da501da37a28b0c51322c1497e9cb925f1b3603cc73d429385261c926ead3f71baa508c6ee542b81c6039c6cb542583da509204fc09f07c950a603d8186a84f1d0c31d411b82363f3a9fbd3f71f72122c7e0542583e20aeaa11c4891bb14fde24b84a31f612ce6323864519611fde9fb82ff1671051e3fb8146a8430bdc5f3541f8cc648e26e8c6490c8e19145954b9d8bce17c45ce4d919b22371c0788dd0a83b0fcc17c8d14a39b100498487d2867f500c8e6433d87fe4ddc19f833d03da046aa07c1ed281d506e0538ab8a8330bf417b899aa82f17e465554158612504e2118366869b1b6c1a6525fa72e039c0758dba87b70f6c86045898b12497aa08d0a9085217440f1540f83de09e2a06c6d908c1458636c9160a773108c3cb93b8a817039c0718d8ca80b5014a05940d1c192ace2fd8ab2a81b03846dd540b81ca03a46c6540980ce00ec045540790520752a02ce7b1bbe03bc6cd53979ce64e5c78b53fb815202945614ab38bce17c45594a6180764dc2198c3092335067e0cf83310345297e52f838114c12eb69fd8baca807500470680ed1b75500607880f31b19473678b91cd1b6532f62f385f119794ffe23f86ab8d56158a59cc2fd16714ff611e8ef4a56f029c56e4ba585e2311a5d1cba317493e161ff81af20364adc1f24bad969a0bc45ae4ba5975a0bd41788ba4975b2f8c17d8bac85970b2c1638f849f3b0b347ce4b3f967e0bdc17f8b3a967f2d7417a8b3ea7f70bf417b8b46a7f338ec1528f64a7ef2cfc17d8b4ca7eb091c6ad53f38bf64fca93cc41124f14fce2f88aa497470bf417b82ff17454fc617b82fd14cd4fbe33385b2a2b7003c8ad51818852460221ac37308694fb632d90830f9d410e3c19042a7d739fc3d28e84917306bc45c529387f24a4a45cc66311714f7e1c28186906f01fc41b909ea3331b6c10b436386c60f920b1d3df02c51c8e00b830f0e450dde1bb8bc7177a0dd45e641c5885206bc2039198823f02c408f81c4a7bb0d841d9436386c64f72457c40b115d4fa67028db301c239ca9f3d1e9042a1b6c3e653e5806e4312932c00724c94f8e003800501ad4f8601d8086a7bf005c00880d4a237401488d8640a1ab43543ec4d8f9c4a363c1268e3ca30306c48c053dd820e0c4e3be831286fb104c1be5307a60e208a92ac3f124a94f6e0fb8bcca4ab193492a53ab835206ac5655321829e4c8295ec10f2755147692392bd21e23494921851ca7b3491c95e87cca7af0c1482153d587d20c929e9c3e907d62fe2274c63709d14bd608992f48fc30a1c1f787e0a7a3001c00b81348633101c86442a9909a1f8418c82a899c3338485d53cf86ea45b296cc01900264b629e6c40507c93f467e8828ca797081415e48af86ea22ba9e4c6dd0f1d471605191c4a0870fc4821928ca78f006400980d4a78b036c7324739885206c480d87390fa14f0e00b801101b14f061bc83528e731ce493152598822)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c7928445090e3c8a3a7c6c71a1512662228499090e124c7d14499888e11147d2849f1f3d0b2e21682ca8603127c7a242cb888a0b2c2438f128597111c78a40df81aa037c223848709323d0206fc447088a035479b848d1e690356869844523ca47dc06a8fb904ee474c06f842d088a47dc06a8fb923ca0b2c869827701be09d47b691d306021ecc7df874f0f9210147dd82a113491d3e180844501aa0b2c7db92a90a9227ea180d1e521a611148fb80d51f7209dc04842cba3ee121406a82cb1f92434c8f284451f7209bc7c082751eda09dc06f91d30472003400d87611f9610b4a198297053e395c3a080ba859747dc06a90d323ca11147dc826f090a3e04379805f04ea3db48e98239002a006c9279229106a46ac75840df9f4212147d540d5a3ee479411c90d3088a4824901827504de09dc06f80d51f423df47d68f6b249e017c41a888d0bb61d947d740d581be4794869920304ea48248fb82390596017c37980d51ee61d947ba82c90e9e176a06ac0df085a47dc16592032412479411c876501aa3f34a198297053e495c72d40d5a406120c3b291f705961bcc02f80df23ca434c13a920904720054006844500360a84a198e971f7a20d4914888d1d6e088488f88d5058a0d14778808902a60352165c0df21a64794901826f04ea482411c8015088a006c7bf8f611f060a84927842d1072218418082c50eca0b2c06c8e8c9d2f3ef47ba924f1f99037e8f290d3240609bc8fb82391ef2017c3798f65106a223411082c5002a006c3b282cb0182037c74b4f65888a479486992031f2209d47b292091f3608e468e81fb052e38ec92bd2a72675493e1508d1ca4530a8429548fb8dda23ea90cc62d1f9d48263b392039e9e47dc22284891e7147de2238f42a3d7090c7c051e5801a0054241808b21a5474e7cb84851f213db622384451eda3bea7e3c29f1cb53ee67dc8fb709123f1a7dcc48f090a3ee27e5cfcb090a3ef28d0d3f7092a12a42508fb29baf121c2498dd6a30f0eb44cc511d88da27fa518c46d1461434e869911d092a121c2228db69bb7127c6ed511da1a64474223844509423cd288ec4471b71434e22384451e723d0c2458dbc82a71ab435b815323c9145e329851691f7017c16488fb0bb515a62b4887aa0ef10940f1469d814e495a32cc6590d3940d641088bf0ae5409e09289e69cc719d4802456f888e11142a684d688af15bc22b48c789461b0446348378d8e20da72fc76705790d661ad83589cab019488e4e43809e390a728c88d2146461c1114e4f8d861c2a721c02702ee095403f4e3f8d8e23be477872a94c31e3493b44e589ea13922d5c6c514c1169e2d38ee10b563d222d3c5a90b4e3ba22cec59b25161672715c6c71c5538de36182531ae138d601a84549c5f19542714e2b8542093c84f4d31809234c49144e298b4a462a713c19d0119388e031937a849b093402881648a470164291913894c300bc530458b868a16942c548c791d2239c475903921461fe44634dffa06a1a12463c6e90052448c6ff93411ada114c2aa866d09c2192c4634e2180a600940bd807e9c3b01149014e198332023a59ecb3d01922f0a6ffc04f02ee269a6f7c8ef0e5137b68138d089bd30ce43e14d098d82128c891490392062a5c1c08a9e9a0b434c7b44c118dd6014447388eb111a428c3fc911f08e605044d34a6189ee114a4d3c4a32431171e2e391a0916712fc8f5452b8de608ec0d688e51a39138e1fd87ce879f0194135808a80471d94011854f288d008e01184e32881008e2a780bd1c0a1d943b1855122ce0f3c2958061134e008c4598e551c5e393c02f82470d82059416280db0cee30443448a60916722cc608c0bd272122ce35e80bd004614e434386891166091c7058a6180c21ba402f870b02ca239c16291ad01b6001c84e81e307a61f42459c0bd1166386453082710f76389a011c061134e30440118e2b091238a2011cd050046382a42fc85f0601008e12386bd00c21224684884320be1ebc3dd8e511c86067421c80891c3a008c685c2a1213d3426375824700c24fd416280d9000e022484e819d1bfe47b47214d059a0a12242498e4a9a0b392424f8e52934f418401e846508c647044d380890dba194413d819724ba1672608ce550912124c72789a71cb514ae1e7855122ce153c05e8e050ec614ac6088d09007a119436e8d050f5e398a682d1671a1200f423286dd20c234143d78e229a13382c2448e089a0b459c12982a11a1238ac6a3884320be347472487b91a09342624484931c12341601e84650dba38d401e84630ca2119436e8687134e15f400790770f5e342c3204c119bce12242498de51bd24d1c3d78dee8a57153c05e85510a7214ac12986c311661bac293870b1bda23a4150905f182122ce36182531c5e38ac15086e923a63042295c54f0aa214ac7178ded1c42149c83086c11c9d14ae35e852b1c56379c293c0570a4d14ae6ef86bd00b2380c293c247058e05921e7c55122ce153c05e8e050ec622cc6f08e371c163804374843f017a14e40f482530d861c2c47488e72072417c85183cf18220a846848ded00b244e423985270a56341401a84552412202a682cd050f72396a608cc0f15be30440fc909f1a3a138432783f10062493c27d4e378f72382c2448d051c9600f423286dd1c6b1ebc72f4e258542) (ReplayFast.packedGroup 6 0x3a12224c41b2501037e20b9280803f10743eb40158d8a3552006c015003e037c0064445a552341a006c015003e00342a785170e8a1114224865326761462165d1511ffd006e7af8f63048a3712006c015003e003400d80b912a6218416549538a72005496f801e90c3005400f886112a6029493989ae90c3005400f80a701522182165c2cb1c1a1a243438d01200925ae270926e92c745b49f4494981124e5a49ac2fb03ee386a356d05d0fb11a96978859125b915be80781d689b319244dd41ff82aa04440ff44478f021aca119c8ad11c1086e2138e46802b1f7c00a40d59052421200ac9990d5a1a9400a800d003603544a480d7088e15bc4be8963126a08cc4b582f501963a54744821b12e20e6c10a8e8709b2090404584d11d31248632489068adf006c00a80d7126a15bc4e8899505ea03722b7c0150036035c0648015126a107494090cd1ce60fe4490933b0add24d620e875b19ca391c173912507ae4aba490c2fb05ea26722b7c9351311111e4a489d90036005406b80d5133227fc4c989750192111c4e4875b237e269417d8e72888f032422282f5210a10544178fe119e2201446d807500f201f407c892113ee26342b7844713f647fc74d498d8bba183c342864514052526214867d0036283249ac935132a263405280cb05e2378a06ac999002a006c96a89ff0cd227cc4fb85f901aa25d406b89eb1fc2236c34286490c8e25244fd81538e824a9a06ac9f701aa19fc0d88d6102a6196c30c4153885219f400d8fef22ea078c3ad815293e7006c50d899925aa27cc38a8085267e183c50186450bba27fc3348015003625d406b882913d527ce00d89f3143719f42148a0da5d245d24f9c99925aa24842fd89ff0cd2005400d897501ae03244f58e7b1fc2153446d89fb0c8e1a124f5d08521b627244f5875b25f1279e91b90e70f892766334866b12f926fe06593a893771a1445b8858905320a4342499993324aac2a289fe9333152c2a28a1e930b043c0c2495fa10a1384067853d24dd135e20e83e4888f111c22284d70ece4cfa497c64d0e631e0c800401f8036007c35bc663080e4a9c32cd2a90cb11ace20287430f99112e2029270826f1034217401f803e0054006801b12be04dc50683ed204e0e2c359873119ce201c442844b081a103c4ec922b13091ace3a48d648cb31d0c683459ba51a4a0c2ba444b92be04dc506842f12be04dc50686b30d5a1a9400686b700360bdc67c89d913760a243a484050e8602e415f42ed83ee085e17d8ef4826f085c1fb80911b8206dc3528447003e003422282ed026e04bc0cb819b075a035449782151436196426d84d70ece431a176c217012240744ec8dc113ce166c3568015137e27cc823830505da0eb449789990896086c76849bf93ce166c35686a5002a00341d08999042a08cc225892f1da63b4411d8ece925f1a9435b878f1013196c2d0c74325990bb604883731b82279c1f8859b05da112c19242ed90d23f5c4978dc113ce0bb46b1864325990bb63a1821781220dcc80e89d91b82279c1f881b70352166c352801f001a26fc10b828705da0eb41d0812f13e60c14208880908960c94431886910223f5c3108d2b053e0702225c44508961e043c185a1146d2026693880906410bb6352800d042e26fc4ec89e70b361ab400f8015133208cc0fb82ed1eba3b3410d812f074627ca723c75b05d1361e3a18d869b830c54813459b821a166c96e895e94771d0c953459b8b3624bc0879026946310a497f45a18cb61682514cf350b623cfa2cdc59b0d4a1adc518819d204e0c5451483a51d2e286c51d8603146e1e3c3c18dc0947727cc35684470d6e111451d87a30f26370c79f848b1e91370622384451b82391c7a34e9793e60c5435686a50d6e18243078a3b0f4628dc3c787930f063d6a514c59b145228c48138315033a283435286b713320bfc74b860f146e1e3c3c18f1e9d2f266435686a514361c5c03e87091b7d28c68138a29141a166c086844707163c9496e895f022a28dc3078603143628c451d4e4789163cf2718c30506f61e4c1be4a29821a1ab400a92dd07f64aac80e908b13b2411c4f98a2912be166c356800d0d6e006c05c80a7204e04541bd8a370c0628ec3d187931c62391c10d91868b37166c731c10d25b9166e4af810d204e045451b84450896196c2cd4a07a75223c440e493b81b2463a430d2731275217e2a8869085971a4432a854f0596398a24cc27504290b2e00a800d21864d5206fc1af0cae398a06ac015001a120c869808901be035474b809081ab035400680150906434c04580df075a1ef424c40df8596035477882cb01aa037c32885f31405037e16580df0d1a19cc88e8a0681bf3adc06f88611d2e1a9486986ad059603542418447088a1c5c3b38765047209d413787bd1ece3dec7c48fa71f520a8492782c910bd3ade4308e9701aa111c22287bd1f3d218606a8445088e21843dc8fb290c3434c2418015001a022422380d5093e218475b8fa490c3035424f90d30906111c00a800d032e3b542b6808b21a6065c16580d5075a280c4308ef18bf2283275bc7bd01a93a5e869827723c90b2e8698483002a0034165808a860310b478a42cb81aa434c22382cb04ee3a5c24383009d2f111c2228f3b09263cd2685c6770cae1a32430c44508964642165c0d5088e)) (q (ReplayFast.packedGroup 6 0x101c0058019016e0d1418b83f585f63b6a18bc1af04f21abc35386b903e6262c20f8dc084ff06bc7cf4279805a002c0f881f300320bc470280b7035e09e420b83f907c909e60058019005a0bc470280b7035e0a1c1b981f103e60d1476d8d371a7626441f5840d19f2220c408919b03da3bd40e183ff1d7a0c5c4c7402d84fe00b405282790146108c9ac901b0c4e24f41fc89c507ea463c4b3840f19f2220c7f090bb139d189e13f802d05e20fd48c78e7308ff031c065897887eb004c00c80d884ff107c0f781f12741087e73782a51d0100b60168423043e4b64211867d03c60d843ec421f84f23bfc4c3802d07422684211839d133e0fa400c899b2832103421788831fc248bc4d0899b081a3c344b2402d84f2087c4cd802d084225949e380c71ce900b60f782791e0e07b477b8d3d1dfe261c0f9834506d20d9c80d802d106a417c44688e9223e3c942e884830e2a27fc795402d805a07ec84f8f2d0d961f24798421f83da09e477b81ef1e0e3bfc4c381f3068a0b1420f8cff06d2087c421905f03f611fc796421fa23e087c10e8f250dd641a42e88f2b098236d213cceff06e609e44c3827f07ea107c23fc1ef03e220343b082e487eb09e41b981ef03e611fc4b281b1260a10846768369122a0e5c4d089590d5e07c435c83f51d0d11fe13c899b018e073c9e38d1108fe268420b83fb203511fea0c8e7284ff0dcc0f781f304fe108c1b4427f84f20dcc0f7894b1dfe261c0f6847f010a1c5413f447f84f20dcc0f7894b141a26dc3578013135211fc3138f0908da26c2313c37304f2252c0f781f319da259431380c91361189e1b981f31dfe09e44c3834503de252c67680130d5e283423f8d6b19fe04ec4d48965136e19bc3c881d3105e20b43f688cb0c4e26c26b5c96503da266c9e380c71d0239e4737932d223d28360f98d6a929709e477f8987122a252c20b83911fbe267a4acc391133d252e48a8397134109e613c81ed12830cec780829f1e390cee15282a31de909e677f833b014625044a580ed067e0dcc0f781ed0ece09e47828ef51e36244c03d8a0c929707b46d7829f1b65250600580130112021c1b989338e2a203219dc37303de3e244a094151dfe24cc0f981ed08020cec0c5940e92833bfc7c48933014a07b44a08fa1010a252c7d1818b02ae064c4ac85eb1dfa0c6c7624fa386e607bc0f994129f433bfc7c4893306e6503a7c4c0a320453bfe77f8f889f3f105c1fc901a9f130d147c482fb1db63c2a7c4c0a308313c3685d89b0883308e40f7800b03e2004c0f6834521423c2c76d82ff05ea10644d0899b084244ec17280870eca0cfa76dc1ef1e0a07b477a81ef214208e40058013047e36cc8de90f90116021c8da91b31db63c6424181971e2a3c4c02d85a91d7a1b340ba441985fe0bd44d0899b08324b62785c1ef03da3bdc783823b1e213bfe11c81ef0016004c0f981ed06e636c40438ced0472002c00981ed03de36c404580a300323bfc11c800b002607b40f78db10116006411e82571e1a134478580e501ae39c27c2c1ef03da4ff47824eff9de6092c77f84d11df6035c8b54f83860a4f027bfc7331efe1f6c31686370fa20f5c3924f7f87a60f743e886310e493df66b285929ef71e6c7ae4f7986ea4f5a3eec75b0fb9374e6eb8dd285d30ba497e80d09eeb003c00280b89edb106c81d4f6b828a0dec3c984131fe133ce2f18cf2940f281c67345358cda150c23685349e3f3c7c40e44e78522139a7b3d0bb0a8a3ff27b2c2f704011136270853f100a22b43f680f709f614c403a844d08d6136a7b1ceb70fb13d863cd87950d753d7e9c58009213915d62ef85550d0a45642ba4f5d8cf21f527a3c6550d1933ae2078ceb03a93cf620087ce9e3f3f848424ef18cea19543ec8eb70fb53b5691690849da7195c942459b8c9a04542cd4ed1848a176a767c099007e0032766c1e507a6072a75bc6fd0fa21c6c09c4e3587723c423f4c0312072417c3f48e349d3700c4385914111d2044c8db49eb82e227aa74cc06d08f53a5e38d86ff0d7503a67a68e8501d2370a744c66b280e1a12743c3310f451c7638e8e47813a13b2006c00d1fd1046e006811a867b003419e4e3f801a473270dc00d26ed378e0068f849b8b00349f640d1801a03426e0c00d22850f8e00683e29acb00348534d61801a4a5a601c00d1805355600692948eab00343aa4881801a22020acc00d02b134ae006930a9a4f0034984412b801a04aa51bc00d2179287e00690b4942b003484148d1801a234209cc00d02711aee00686ba804300340104a0d8dd6014412a8027141a088c50a838500fd285636191b90fe9283602886c304aa009c421884520be1fe40fe839100fd280e82a86a909d9051e027817101fe051c4f549ff8dd6393a4fdc06722dd27de02291c8893300ec24c4893912648c24f9c03d08c527ae013804f00fd2766081818b007228524e8c06504de45124e4c6fb04de4e124d7c7e1110926961358e26933b1ba472749998d8a00d415093268b3315642ff8598837704440dd4203801a0afc15d8099040526561508e3e855707dc15549939dba36d40b88ebe931b45849e487d2869f00341a793549313002487e497d917e22aa4bac6750fa925c696e929b25e1254e84a861490c3108c3ed45198cfa41fa28bc7271ad10b367878f59059a) (ReplayFast.packedGroup 6 0x17c11d8d4d1aa2162c6e180270b5e223446c886f1d0a0b1404c80d900d23ba4728809700fd16be36191168b171b0c379823b222e0c7644691f31a8e3a120fcc6f30476420474281f91eaa1b0c6b8894111ce47cc70b41f984764204742806101e2385c01b91f3106a22449088f3f099a3fec8d98f5704ee1b1c3a782a11e6600c40fc8ecb063a3fb47ad422384463b2c0d391db106a20f47a890a3112a3da442385a50aca064c30b42238de6017c4ec88431136088c2c58f688b5b08ec48480dd00c6427404580891ea209dc0c5898f1e6503767a4823b01ba09dc87c8f51053b17642d38bd081bb3ba4366823b1a9a354479988d521ca0d244218d052072417c2d685af108e202c927829d0a7e03724c7d1db1d9523d603381f50432238c25a8f5501160224361890504f6064402d8ee88e9b1edc799447189e61c6437386c10a421d342388def11351d362908719112223d43a6498b8f7e3d424c3c7b91ea125e63df8f3292db134c4b3c0f31b85259636886cf0f951a2e30585510d1525862be864092b30ccc8f4494f801200140b4494b807647e24a0c25326a522be33c8940867b0cf445746b58a8a1ad21b4c41306d106ee32681ba925f0454497494983623fe222bc03308ad251624a8dd69283055c887493d8cd6360a49dc0511da124de01c8e228fbb109c3ee45998ca21662499c4d313a124762008a608e3b09ac72a4523891e148a1f1c3dd07c51426284871c89331b5424c473b8e76419a48ac4bb22cd025e11d809685530fbc154488b9a7240221e8c88b07a11c8e1de8cde836706cc39148af8362498a406c2191789046e1ff811a8ee30fa44574739870a3f72353c38525911a5e33e9410841b1b3c1064659882e4a4a20cc4050e710fd633c8f610fb10b0620b903a84f319e411ec3fb083a087e7b1907e83e30bc440641c380b6176c7ac90fb1ea502fe20793cf1fe9006639392a68017006400590230ee2101c3318658816f0dd418293d48017002c0f781f10d4d00760528e04802710146c3400b883207b49e3800b047202dc13c8013038613bc3a083f51cde3a0410f81fb23061a5a009c0b7278e0fd46ef400b816e4f1c05f801d0016004c11e8279038647649cb854d011509e60f881ed080a1d0c160423da78e07bc0f68e031bbe380413c80c7047a275213ccb3f1c0908f606389c5127a262c207864907da0bfc11e9157037d02fe00c891504f202fa48ad2ab07f6198c2d08d06840315141004771a54e02da35cc2f710191ad617880cb124111161f88ce6803b006432a801d080e49cc22245d18d4a352a0e1c5d103851abe3b89380805b15f4859401d816e0074005801300324b7c313855101b2252200ed273005a195435a86af003a1ae400c92b91a9619d427686070c1a1e8c2b187d907be1902489c76305cd20360f980c7201d1b2e1f6864f03791a9e21393a08ba302944d6447f8aaa166a19dc9411c260cec70082a11c0910ee14f8d76873b0bbc217433d83620cf21b4c14519e50d9e32f93a2844f17bc11343418bee50ea19ec42920350c5e21782cf8fbe474213fc663038d07ce3359360817f107400581f1002607cc00c83fb062e0f9401593550e4e10ec05f401b8036371c11f8f7684f30fdc00581f103da006468c9424844f19bc09f8cea838724dc054894e816f002c00c80b70e92089a07ad3492175037632584e1240d00b60f7800b002607cc0f68019005a03740e1827f0f020da4211836701ea0cf41a080b70316381c04487150f6e384207ac0dd03860e7421181f303de00b41b48075133e03d4676800b002624cc04440f5a5b225b40f989c104f20a1c20a82f101ea0b3c3ff439d83860374499839c8833004c00c893a873b0da40e181ef0016004c0f98019011233b406b81c303e607bc13f83690016004c0448ced073a107c0f882e2873b07b49e3839d07eb11fc4b380c9139d0e7673a831d1cdd0da606e81c3281d09fe211827f0386037411c802d0d4e07bc00581f10d7207cc0f68019068a0da41b38317016e38047018d011c0e44642b2839d0b2216346f88e091bee1b340d38835107a223444a911f08aa382c24185d0873b00b40058019062e02dc0e18e070f7a383a18bc1af03e207cc20383e484ff002c00c802d1c2a02dc05d8407242909e64b680c71381070e0058019005a03741ce83a1074a070c05b81af080e108c80d41c3a046002c00e812f1be209e418b827f0386247218bc1c313b509fe08781c3128909e64cf8915021e24da06ec02d0016006406e898704f20dcc13f80b7083109fe01680dd04f2261c1a2827f13420bfc76d4279930e0c5c785800b003202dc05d898703de004c0f68db10d96464c4d091b1070e267a06ec02d03e207cc1fa80dd1a0209e44c8841707f60f9213cc02d01ba070e17e8e0481bb0fd413c800b003202dc06e8f1105fa1b2c4c840dd8016006405b81af07ea09e435786a703e2004c35c81f303da1b2c4c882fd1dea203448980dd083e37046f181c3131e0c6c75e4913801607c40098019084205446f189130712263a406c1ef03e60d9c870842101bb262c9e380dd12c11b2e20b92b087eb09e417d8f851e150c5e0f781ed1c02380c11e8e0684f30d141fa802d062e340413c86af0d4e1ae40f9898b083e37041fd89910fbe265c313c67525d10c5e0058019016e))) (q (q (ReplayFast.packedGroup 6 0x8ee7878dc31eaa130411d84af0dfe3d62260c0dd1b8512c66e180dd004a3d5424b81c31e1e014412f8ecb00863c0c2588f571afe23ac07684c0896301240128f552672261a257c0510092241407686bd1c2e3d5c28982b721ad070e0128f5504be3b2c0218f0303863d5c35e84af1eb21b9c2588f49092e014c38580f301da23ac7a684c19c2e1fe491991551ea112c602c8e850e0e08ec06e44af83863d5c0128f5500863c0c02c8e851d963dbc1328f33095e3d2491a84b1131512be12f84970dd223b4710423b895e0d0a0fcc7bb1e65070e0128f5500863c0c06e804926723d443da87bf1eb63ccc13289588087016474280251eaa3b2c0188253038613247ab86d903f223a482f921f11a6385c14b80430a26435a0fccdc31eaa094c11d81f91e910d6e04c923a8477025c7878f5504a607d438384c104761c1c03581ef1ede458c38d828306b60fd481e44c99b86025c7878f5504a600c40fa874f107a417c3fc88e903f23d2438384c11c9e27ac3738ee91eb23dbc9a291628983120c1a141f9892e26720e1c0971e1e3d54129803d0386417c47484c11e921ba40fc8e4f1e66120c1359370898301ac8ee41c384a6487c469874f1c2e0a5c7ab8513220901660128f5500b23c0c36182530386039c6e184b5098e3d247a68523222235c211dcf590dce393a0fcc6e91c9e124c11d41c380b23c0c0128f551d9600c40fc80971e1e038c70b81c3079f41247a441c3807a025c78782531ff63d5c3a788352146148c7a682c3079e1b740e140598dc201240128f551a9e039c6e184c104ce019469891c71e921c0402c8f590a5a3784241913901c6227470b88f726f21d447ab44c181ce370c37080c3004a3d5478782c71a8e211444f84c91e92148c7a684c705861302264c0251eaa27ec25a86ff05ce13247998511131612d42e345119e663c3c0128f551d963ba41b6817306921edc53d8f5b22120682264c271281113164bc8f5083f3039c6e140259e42009474281f91e9a483c260c0e31c2d07e60128e8503bb03ac7904025804a01846e1817d9e4203cc0fc8f4c804b130478180251ea213242e0858d1eb605f413987b31e6505f62608f03009200947a884c920c23c846a7920d20ca3d248ef82d503ba05f47a6920f26e2144470b41dd8dea47f20becf211e1e3d640be9021084a1d1485f91e682fb0b242908c4d176612441218dc31c4e3cca012d0651e923c842608f03098a370c6a7920d1e1e0914765817d004a01442ee935b0ffa125477485a500fe1fcc446893b1eb20914028807f0fe6223488f83451ab60b140b681dd03b61d8402485ad04e606948c545ad911a356c16291df05aa0ff48d6932f275913160248275099a4dc2260c27b1e1e3c842608f4d241e131470b80ed1b8609bc01e93708a2303b46e144c184f63c3c79084c101e6370c13788fe89833c842668966853f1d847ab427b812e3c820e1c1c31e6508ee7a8910903871edc7ad41ad83163b2a04bc29f1e7e06b46e180971e9208ec742934f1eb2070c7a688e31eaa00f425a806703ea086431f88f5094a3d4211dc1c301d63d320e1c1ad1b86025c7a4829f1e7e238c7aa86c3122a4cdc7ac8f5705421c640e18e851a8e23bc42141c3835a370c04b8f49122a3d6414f8f3f266e3d5c38c88e3007a12d4033823b03ea08649b8827b0112064477481c3132a210a14fc4c1053e3d32260c5d51d0a06b46e180971e9208ec2888f59246a120c26084e51eaa473c70b45118baa3a140d68dc3012e3d2411d86ef0a22139470b8037235e3d5426085ac8a23025c7a481ad1b86019c241849b20b23d5214fc5d51d0a00d40d68dc3012e3d2411d84b9122a3d547ac829f11a620d482f888d11d2070c8a58ee9093e22cc7a8429f852e0a8414f8f571c2e144488245d5812e3d240d68dc300ce07d410c805701c6385c01b80eb1e9a12ec48a8f5920b63d5431f85d51ea1176e48a8f588b173d3425c81fa835b162c0d68f548b17162c79f86cd00a21bac2518999120a03cc7ab8f590b5f1d8c7a6458b80a2025c7a4823b035a3d54375858b0bb6351c7ac8e85246a12bc06e458b804e210c446905f0b5e487c3a784830447385c7fd8f5683f7039c74241ad812e3d240738e85097203760798f4c812f025c06e81ad1b8612442458f4d1e7e07e69078846835b037424180970de6017c11d81f91e7e00d424284871e9a3d4487c8f33035a210c82f880a835b08840d691ed058a3a14774806122ba42720fcc0970da60374241803d08ce159411d81f91e9a12347a8909d21f2442443b8ee91e663d6c765803101fe05cc08b41f9812e017c11d81fa81bb025c02f823b0b16370c0fc8f4d01ba3cfc0fdd337241e3d5c70b81fb106a22342ed87651eb1037604b858b1b8607e47a684d108d608ec06e82231e6609dc0c8808e8b1703cc7a6858b108f03b470b458b804e025c11d858b106a202e3a786c78ece3d5a2c5c6f300be223411081ad058a3a1404c80db235a01a488a40979eaa1b1c2c58dc301da025a2c5cf550d8e1bcc0fc8f4d1282162a363cf550de608ec0fa82190906125c24784890926370c7a68f3f1ea2162c01e863f243e018441a8e85111a06b22c5cf5503ea086470b80970906125c24484931b863cfc7a880370a1e18fc7ba937324421974201858f1f9d025e70b86c30de6) (ReplayFast.packedGroup 6 0x33477491011e9238a47b4400d80de3c0c0138f0f049201440128f3f005200347a4809f1dd244040388f5120b615ac7a68f5b01e21a543628221010e3d5a080c93b1e4103c60128f3f08a6357427984f51d963d5c6f48e16813f00347a480271e1e09240128f3f005247b434c86ef08a63d643b08f5709e601567a684b9019900360378f03004e3c3c1248051004a3cfc0148d4f11aa356c88f8ee9058a0d1400688a10ff6060402a807f1ea23b2c0b780450206451c7ad86c92246159409a832b066e027c066c1fb1d09027e034809f02c500360138f0f0492447c1a383451ab60b1446a8ee900de3c0c7b490b90b4a00347ab8761059a42a40b6400d8cda01440128f3f005207ac6a68d510d8a50d422985550c961384006887f0fea232c0c085b6810f009c787876106163c82006c4e10cda3ba40f680251e7e10f46a68d510aaa1144325887f119616dc6ae8ecb010e01143f28093019a003474240878aae0404315406f84ae009e0128f3f004e09bc6e18f2100de122c24e858b1e9101be0378ecb004e09a4781826f1b8609b47998f2103de03b470b81270fea417c0788086824f039c721812681e3009479f802704d23c0c790826f1b8600a41368f331c561b1a037c0251e7e009c1378dc304da3ccc79082691e0608e40a7883d0ff2039c74280551e9212e4043405589163882013cf2102d23c0c078806f00aa370c0128f3f004e3b2c01980e71d0a12e47a4848b00a620dc363416980aa370c6a78f2101da039c70b8e85008201ac8e4414f84aa069a078c055010f3d340bc8dc280df01546e180271d9605ec0b88f3320e63ba202ac0551c2e01bc74280e31e4101be02a8e17004a3cfc6a791e11e061b3437d80271d963dbc7908f5901e23d3426887671eae13dc89a88f3112a440c22b8f5a80ab009479f8d4f23c23c0c366806526561bec9c2841f068a009c765803700de01547b782d7180646d48bb80871e92120c269814f1ea23ba402e817480df134442e40559d0a00dc0328f4d00de015489f8f4880ab3ba402a80251e7e353c8f08f030d9a1bec9c2834500ca009c765846b090a05d47a884d3134a05a404641758b4e05d20b4cd4f23c23c0c0138ecb0df63ccc0d0816909a6440c7ad406f806e009479f8d4f23c23c0c37d938500ca009c76590731e660a647a484852326064c7a8806f23b505a60128f3f090a0c7c037c24f1e41009e01385a500de370c49981431ea224dc2d3406f831a01bc6e18d4f02fa3c0c4fb81691e4101be01385a5126613440a18f510b46169a013c027240a3c0c037817d1b86134438e417d804a3cfc36687671eae1d947ac8f210e320944150924f107221ac395406f804e06346e180650072065c043402780de3a1401381fb1b8501be0138dc31e66009479f8d4f00d63dbc4fb8f211eb2076c78180f31e9a12e43b38f491eae122c02986ed249e42942394027926e019499586fb270a107c6a791e11e0600e479981ef004a3cfc1b5830f004250bc24184d11e9a077474280991e42385c12784e4804b01bc6e180271eaa00948938f0e804b3c840be8025004e3d5443b8f5100de370c266825b0b46169c2ec8ee9012e3c0c9028f330486203212dc0271eaa01bc6e1822384ea066a013c2231e0601bc6e18027098e3d342658f51090605f47a486e9004a096c47390a322a6148c7748e8504f63c3c0f78ecf1e42250470b425b84463c0c0378dc3004e131c7a6817d1e9238dc7904223804e01bc6e1802504463d6c2cb8a11261e0ce49128fd9010a04ca111c02700de370c265824a82fb01bc6e188e3096a009c7aa406f80de05f47aa41fb81ce3c820edc25b1e4101be012802700de28447ad818d0986092a037c06f031b3d340bcc0f31e4101be0138483004a130c287850d1ea2385c7ab806f1e0609646bd816f02f20634774419b84f63c0a0c6c103008e1164287850b1216424a037cf2101da385c037850f01b901be0128a11243a01bc7ad416980d607ea093cee91d9e3a12057c2651c39009e0128fed1eb61edc0128fed1eb6009c78185c100df163c12540279e66049c0128fed1eb61afc023819b03b609ec787826b1e42370c013806f0b1e1f9c94884ef1eae1d3c150883920be21ac474872d0d361c2a037c19b04d6370c0138f2103b600947a8806f1dd2013c0bc80ed106e088a037c1ef008e040c6ab818d00de0d740b480210cf602bc2c290490ba502be02387e7015e424a0edc19b03b6095e13d8f0e83b709ac12b8dc28337076c6e1827b1e1e066c12bc497079d066e13d8f0f03de049c0128fed1eb6011c0cd82570b1e1f9c2339291179e1a7c35086190ca61e0c71f8bba84af00947f6824b1eb5066e0cd824b8f6a3d420edc025032e023a093c0250472049c79981db1e0609641208dc30e3a3c3a0edc6e11c39049e11c8025008e098412b824b1b863c0c787894b0dc21704093821483871eec7aa4025804a3c8202cc7af1ea901263dc8f5480874124787402580863c0c0e184af0996016474280610092022c0128f55038612bc8848f5b00863c0c138874c813f03640ed809e84773d4411d8978895f00947aa81c31ea2010c78184af047710e411d44af898a3d5211dc7b51eb5070e0218f0300b23a140128f551a9e370c0e184b11e9208ec24184a7095217048308f4d1ea2161c28285bd1d31)) (q (ReplayFast.packedGroup 6 0x261a017c0011b8600347aa86eb004a3cfc00a80391a9a3544235835709b600bc4738c11118e22348518ee91e66351c9a081951c523a12017c00d1eaa00540284001807200347aa8f21005e3c3c04b8f0300023d34267823a800300047ab8f21005e3c3c04b8f03007607b40068f550dd600540128f3f1ade01fc11b8e171e923a1404c87c3056e019c88290e30a2a046a000c00d1eaa00bc78786eb1e42005401c80251e7e1b04385852711d2239c742903900c216ac70b91f301323d2425d8f4d233a00043788164805f00347aa8039005e1ba47a484bf1ea20034024402f805e005401c80251e7e00347aa86c10e16475447384ef214600d47a684f31ade3d5c70b8043097e3d242918e85235e441415b8f028087009479f8015001a3d5401786c10e1600d47a68d6f1c2e23a481c8f211ea21ed47ad80f11e0646bc0758e84806b009479f800d1eaa1b04474903908aa159447390a3002a00e426784bb1ea23d243da8d5d22a63d6c7658ee903162764081883f1e0500be0068f55004a3cfc0178033006a385c7658f0304ce48949bc8f5b1eae010c3a6401580a600546e14053801a3d5412f8f20802b00347aa809f002a3d5c0298f0f047200347aa8d4f26f21b6c01d834d1e42385c10a821305620974799832906b2038c87982dd1d09014e00680711ea9005611c800d1eaa009479f8f2104be091c129825d1b863c3c7818f330086385c07180151d0a3dbc7ac404388723d6c01c800d1eaa353c15982351eb2010c7a484bf0495010e0068f550072010c7a684cf0495010e0068f55004a11c479f40399e42014c7a4808d0086009479f800d1eaa017c81c80551eae16ac70b80391b8600a49c184ef1332039c7818e850082435c939855280ab01647ad80391b8601bc02a4059801a0162037c0391b8601bc0068f55019a3c0c04481f8819b009479f800d1eaa1b040298f490072370c014805f207234242b2905f03fa0c5498183430199010e00680431ea902360068f55004a3cfc01c8dc30052017c81c938309de417c7a684f5233a385c7ab806f0f761ebc7998f5b01123c0c68e82970f8e1f2404640438dd6010a046c0e9247202f2044c3330f8501be0068f55047201ba029cf21001a3d5437480251e7e00e46e1805f207234242b2825f06ae3d4488686e900a6239c47590a30ff24d044d385a502de185a037c25926f23c0a02fcf2111d2009479f80391b8600347aa825f2296039c7ac8e85246a3d24374910c8073009479f800d1eaa02247a486e9011a484c0128f3f0072017c787806502024514765808d001a3d5436090391ab23d6c0378f33033a10e453187e91e05040602f8f0f001a3d5413581f8807300347aa805f1e1e3d4401c826b12f100e67908f51007202340068f5501120a748f18978811b00347aa808d013f3c0c1298f20811b017c6f08f0e807300347aa80251e7e00dc01c803b1c2e3b2c781856d0875022602f8042810f0c3c085405f801a3d5402f8071848e3c8202fc05f1eae00347aa80251e7e1b0479080711e924d0c7ac85af00ff00347aa86eb004a3cfc3608d7111ce35bc18e8e1680e33c8403f80711d0901fe0128f3f001a3d54360823700ae3d3448285da80e3019c13d8f031e4200ec0068f55004a3cfc36092351eb224148a5805b11d23ba481c88b31ea235740d6808880bf09ec781803b03da00347aa86eb004a3cfc360870b11d2239c81c888d0b56385c02f8f49281209c47908f331a8e44dc7428ee91d9e4274765888f1ea1017e0128f3f001a3d5437586c10e1623a481c85ab1c2e239c851888d00be356c89c91f301963a12037c00d038501463758025221a3cfa013c1931ebd00360138f0f03360144037800d1b86009479f86d5007620ec7a480711ea2134c0438ecb00fe067421c808d0e2e3d6c03086f51ab23a148898f5880ff00346e180711ea2441c77484d300a201bc0138f0f1e660db41a4807f1781021e0068dc300e23d44269806f1c3101c60068dc300de20ec7a4803b00a2009c78780251e7e01c490284391d963d6c6ac889121463da48de85a680e31ef4799405180de00346e180251e7e120c0288f51090e24247a4406f801a370c01382231e1d0146241806f1e061b5402886f91e9101460138f0f00a23ccc0068dc300de3c0c01d8483004a3cfc2428f4d0eca4dc47ac8e850a5a01c403fc2431e4101c6013800d1b863c3c79991071dd20d241b68bc280a3003487c8dc2801b009c78780251e7e00347998051091612847a48f511e42025c78186d5065d01460138f0f010e009479f80271e1e01c404f8ecb00fe014444986c5053d027e0068f33004e3c3c902819a80ff009c787807f010f0914790407f9eb201c40068f33004e3c3c028806f1e06481476591550fe622340804071801a3ccc7a880271e1e01c40378f030daa09cc790893b1eb21bd438b876512da3d32038c0271e1e066c4219039001a3ccc0128f3f240a09cc7658d591eb60cb402ace1701da3c82006c0271e1e01440128f3f005235346a8824900de3c0c02a800d1086211481c87f9113e060403f8f5102de05ec0bb8ecb1dd2040c88091471e923d6c7b490b90d9219b4229912309c2192c2b382ca80ab009479f848b093a01547a4400d804e3c3c1248051004a3cfc014800d1122225c85187fb030201fc7a8816f02ee) (ReplayFast.packedGroup 6 0x80c4a64249881e087211bc67703963d1a10ec0c903f1072e33a92e90bba072c10e860d03f60fb432781a1087a110c50b82491396339c17e840d1042345445f87b30ae108760e5867525d208740d08617212a08da12ac40d081e25a211bc64f034207ec49182491396277c177840d046d072e939867525d2072c10e85dd034211044ad894d127e24e420682ef050e0954487823b126203044aa874b0a7619b406587e284ab072c9398939034225342ee843d088610fc220860d12ae192c2a480a909f622ac45288bf09561ebc2b8417582ea488a0fdc54903f5094e3ab897484a310f421f807b0959072e10e84ef04a2195c0d78675034223e412981cb0eae1d9423c82550b1e15f4979913c84ab10f421f8fb50f5e3eca0e5c657035e19d44ba87db07a6108c7e781cb0d62391c2c04253835e16442c4913d1f9e486c87642518342087430b92e1048d093e47888ba848f195c47c81af0cea4bc4953902326061b5c39987630a1203c44ba421d89de068430385ff043a248c2a481fb0496243a10ec5ff0ce617740d092e9049e091c0fd821d0a92285a123c1a1129a24fc2a482f7048e49cc0548938849f17fc27786070497195c0d7867325e24a9c36b8733020e25d43ab808900fe1ddc28484ed27a209fa124c1a124e626aa123c07b087a10fc07e84ad114a200a11ec4f912fa15c211dc66f035a41e49f4423787da0e248ab8d62846b033c0fc422387be0f640814221884e040a10fc1410ee106862a881a0842b117498841a183421a42101c53f03f506862ee86050c16184410a81a10886080c49489110852040c200891904271e0c2cd420384060fb40d08443087e08744bf8a330caa19d421481030fb210642008791136a278c052810f0372207446182130b65087621e84430c9a044481a81b4842b184430586050bba080c0d08443087e0854498898112220e5c20381db020625bc204842702821e4c4b485b905ee233442d8875085e0ef439c4215887a01344ab890f072e10a432a810308320f9c200893912860bf43c18113031a230442d87f1253e10ba109c66d1455082e0ba88c50b69080e2a8869100be080c4a3843d08861774302860b0c222814500891f0c9a04442b988c11036209c353815513d20f9c0ed42038342154402f804d12e507f6203810283f710f422093810c9e1a720fcc43f088219c482690ba83df10fc220853f0a6107b633793e90bde20b446581ac83d706ac22184410cde17bc43c88c5035907763cf85d88387490443e41a190be1774302860b0c22070c495892906d2246c3378443087e07ac2d988c5034219340ee890e83d71e4467e41c38c1618142ee843d088607ac45e81c30cde06b4466883327d207b402f81ef128e1934088857283df19bc0d688cd1066101c081840919dd07b6302860b03d622f40e185dd0cde06b4466883327d2017c50041c39466070c325864d1446054c4ad41eb8c1618142ee882b118a07b430d81ad146619340f541ed8c1618140f686710cde28b20f6c8c5105617740d68a3303862304413805f140a06d40f5d08712b627bc0eec40703b7108c08141c38bba10f42218573021a044496e895a835b110c21f813f0b6906862218655117a10f42b887810f063cf448c419b80f20e340c4418d8aee18742bd418b840a1c4c14141818bf62a8a0bec28907aa0c3c15d9019008200820bccd63271a3e0a0bac441088621e20b8c381070a0dec545416d8cb604e20b4c407283d002e20e83fb0cbe002a0acc12518e5015e16380570439002e005821e829f002c11e4139801609e2095c00b07e9049e0058ece8237002c7be410b80163a5a083c00b1ec104160058eb68207002c77841018016080a078c00b223503a60058dc481bb002c45c40d180160342066c00b1ac902fe0058d60815f002c6aa409f80161d5204bc00b1101023600581588113002c695407f8016349a039c00b025501c600588d680df002c50a405f8016234202cc00b0271015600586ba8043002c0104053a2561f3a028c3d50f921dfa027c5810c2d013633b92e68093194430b404587d202fa01cc387283900d6055934b1a2d00be328868a805319dc3139174804b153c34740159a5e01142cf400d8416386a000c00d1eaa07e40068f55004a3cfc00084a31b8612247a48067093e3d44241819d23ae3c8470b92491e06025c787870701c60d0c74240019e4200046e180dd005e3c3c00a80011b86009479f8029006a039c742806b001a3d544749039270613bc82f81ef1a9e00e42d5924f1c2e3c0c04c90bf0082036421280d1218a02ec16b840307ca041c0828043a432078a01cc539005e3c3c0008dc3004a3cfc014803501ce3a14035800d1eaa23a481c93831a12239c85181ef00721b046a68d511eae1d8c7ac86e700863d2425b8f511aba3b2c0768e17217e3b3c03940438c9635b49a085290a4a15540769206806b00d47a88015001a3d540128f3f0002370c01c86c10e161ba47a484b701b900d600a800d1eaa009479f914b1eb200bc78780011b8600d47ab87bf1e66010c026804f1d0a3ba41ae9162808700347aa87b51eb61efc799802f1e1e00046e18015004a3cfc6bc8ecb00863c0c36f80ae808700a415088370bee35da01ac00d004a000401c85dd0ec6137a017c0011b8600e40068f5501e63d340178f49096e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x492130c083262a02040104215871203d620780f483cf412c29b408d8cf602340f3416d842a00642f885e70fbe255c4ad816d128d097e0a28ff520f216ea10ac019042a09440fc8a3104b6097c2f88a2a84bf19a400c82150356408c95391610e4e4bc43c080a325ba043421e844308823504340868310f6481c79b88bb25b6288421e84430c8a15e210ac019254a097a0afc65d02be0234039821484bf17ec2f3824f125507e62fd81f884b717c44bf42558be22802128c5e70be228ca0f0c67b0ab219740d781e11d9a453c04641f98be224a20e1c53d13f9063609289e48033063400c8025038628e401286630272282c33c8407087a110c9548a3b049e4ba40fc89bd25e2422451a89d707d61e044f882ef0ae20e04460885b062d070e0e1818d049e09420f7c66903dd09460e186790fbe063421e84430cc64bc409c81c50f0228044b992e90c8a15c44e388bb1fc242144fe424fa54e4bc4399806f047b1d5c7bd41c3831a101c00c81c5130228b40d585450386191c9548a22835b19a4297418d804a257412f802512ba2554334801912b610f4221843f088219e483f818d083a1d2c3ec879b0f2a02241fd800b04761f344a889570f0214f42b8824f0a5d0636321814e803300640c68947035a00944ae8667088610fc11e879127de232c46f86852556096a11ec019031a251c20e81ad004a257433387d70e9625540f7c54503a506b600c802512ba191c4a8818d2556251a0c6c019004a1f7c4ae4019835a054c0c68019254a07e200cc025144e110c21f801911e2230c517866d03de16d406180c9019604ec4c1917d13ad0066331843d0882229c45d823d04a2006211ec025087a110c08681230ae628d20c6c1ad02a6063496e8667087a110c086812303f228842b988bd11ba08f4342418d835a199c21e8443087e11042a5864725ba043409181212046028c27d818d114e22ac45689e31186219c1e083cd27de4bc43c087a90649094601280a30152073420189bc847b151450e41f9804a07e451a864b144d07e632286471441006600c85008397110c21f8254835b06b44878025125a072c32381531249072e012892d087e110c0e5879127de233443a88c5117a10f40e292a725e224443c087750ae224a484a89191ed6246c3ce808883a710fc220852f11621a120e5c025125a48dc6728911122e249c20a80cb0a8a07e20d6c1cb027604fc0d69115126106b60e5813f035a074c3ef813b222a25ca0e9c13b027e445412841cb835a072c130823d03a60c64128c3f925520944323897684c3072c0d6826104790996391835284c310f496e826125e2280435285971e71098621f84430cce16d4466881b25ba04340c2931325e2101c21e842d02a6432c789423d83a6255c11e825f8fbe251a11ec9310cfa08ee32d814e83ab19f400541d3887e110c33385b5119a206c41981ab047607541e4820b0c86191c0e98947255625420e9c1d50812074c06489fd22f60fe40868435030906b6012823d130619bc09f81ad119a20cc0e980c9145d09763ad93b6846f00944c1853d12f5072e0e58237004a25743228667039624c421e8443087e48dc3c893ef118a232c45e88df0ae61a1408989430802460412dc9510a7a2552128c0251306199c221843f12f61514128868512d2236c67288c30f224fba128c43f088215140658685116214c211ec0c10e9648dc3c88025088610fc2208a2f0cda16cc46487ed26da14da11bc2370c8a199c21e844325e207143c08571117a2374342897b0a7a054c4bb4237804a07144c14235822608da0e5c025088611040d5823b0cde04fc0d688cd119620cc0ea83c910fe1914325895d1416289c1fc92a8831b10f42218441031906869558a1c804b017c0e589fd039600944b992df0a720972012c1cb25be14e411a8025140a06844fa85e1087e110488a918f0276030c5d789fc846b072c02f89fd0396017c500823d12e608d4944891e847b072c0d0805f13ea150c0128a050cda110c21f8441222a463c09d80c30a6222d446585eb0b6908d601281cb00be281433781a113ea17b40d688cd106633bc20a823482eb110c21f8174831b192c27d897d0ae5009612f8d4b0c0e17fc2ee843d004a096c132823d1442249412888a3117a098432a8e2f12a245ec3c0810d031908f6132825b04be352c30385ff0bba10f411e892904a2228c454826912ae47c405184fd0e4e12f2134c43d0882029c32784fa847b096c11e426584b600946a585ff0342283c50b823d8c96097c6a585dd087a110c22084bd1c5e1c9c3c0823c84b70684012826504b6283a132c0250a92150c50e40258ca619cc01242618c9a097c6a585dd087a110c2b887811c5d097e0e581a113ea097c2a189fc84bf072c4fe81cb04be25cc6a591150b9248da12fc1cb04bb087411ac627138d087620a82348387110c21f8441043a032433883c90385096e29f8a1284b319cc67d420b888610fc10542378f0606320e5d2b9039609640d08627139a0bdc50e843f046e25dc12d8f14849309240ea425ba31e48d434b42598396068495c8a0e84af10040ed4255828a3fd4124d0790b6908de2a1824883f711e423d869f000a11920e5c23703963b4c0fd425388ca16620fdc67525d206840fd420388f249a412941fb84aa080c0fd8549126208744aa42039426) (ReplayFast.packedGroup 6 0x1ec8f74019819a48da001c0190005083e33880c9140d082e8428cb883df10940d8874507fa0a2477591e7234a02cc0f741f9818e032462b41ef813e4d5c17441eda1ba0b4a0f5c2f7081a0a1c7ea8cf883a70c1493c41cb8a8a152c66841ada34a3a1a0d0cc1d17b207dc63e418d8cd22e620bac2fd1749054609e8e88829f053c5f682fb176d053e17882f5175104b621481b107f6146469182db226648da085c6771e8e43bc4b840e59e8e43bc30b4053815e05f200ac20f248e005201ac70302a1009633c85590cb61f2c3e8878907a60f6409593190fb5006601281ed029e04b4221843f083a00d433e923704761e4437e805301ca1d4c09580550eea28b49f788c5100e04b400c86b31366345c0d040e5825a19f411d805303da1d2c00c80250c9207ba029c12d004a094468f81f8806b00d4096841d004a07b43a583fb029e006432492a90eae1d4c4bb81e7025625ec11b8251035900d6096841d03da053c01a8753025500d6012866b03da1d2c09680190c9200d495587570ea6288c0f38a2d0a7a09440e94035804a19ac0f6874b0bce072c07287910f4a014c4f6875b006a270a029c1ed025a10743ec862d259a1c6c2718639004a179c33583fb029e006432481a9021607ac105813b031a014c50f809f02ea0db20c6c1ed025a0f841b8836b05b205d61d1818c821704b496680250bce07b41fd814f087e0f2408580530ef205d409d837106d60b641d1813f031b07b43a58917006a249a0bac0250cd6110c21f824882171c6c02a810b0dea3602072c0250cd6179c00c86490352110c21f818d02ea4fbc1e483c3118a23344038833037e03940eb41ed825a007c7bf83fb20fe18b402c8703259a1c9c2d087910cca053c20e812b255600640128649035210fc0f685e71a8a05d20f6c025003226e45118d7d1459063601285e7031900d60128669087e110401a414f825a1a7c350814f03cf0fec074414f804a053c2f88683025a09440fc8d1f0cf24ba412d8a2b043a274a0a7c1e70d421a7c0968019004a19241fd873d038603a4966878100fe18b40a7907f14561d2c0d6c66903a5053e012812d0032192421e8443087e11042b888bb11e2053c83f89e10e9606b20f3c0250a96079c0d0812c83cf151401241c38e7a50aa096c0250386079c4fe866903da1f6c06087d71efe19e44b98791140a179c0c6812d0a7214f44f489f9019a42641b341ed83ce00944fe80190eae1d4c0f6865b00de078422583670e4e268c6be89f883db00940f3874b13fa280412a80250cd20064324814f03a6277429e8401255227e20f3c7df0049078632d806f0f95070e01287df07a610a42138973138e009495489f9038608744fe418d803200943248443087e37fc9f74151a07a120403687c4825b00943338443087e097a01ad085019e079a012c025006a28d40968a390bc6009401a8a35031a053e00c8443042500d6012865b029e1e040a88983085219f401284e31416006420c87cb0fb626f439387410eb6289c01a89d682a300940a7812d147219bc0a889f10f62072a0a8c025145e00940968a390cb6053c3c084e3141607b449681e102a109a632d87cf0f960f543a38737019a046c860809e829f009432d812d14720064221843f145e19b41348a0b07f6053c33e90951306279413689f1211624b409f85ef021e0e442da910b030909b6221843f0f2605148198f6a84d3009432d812d147200640f0826913e21e4c84a844b13ca26f4182837d130606c433e922b246e03044eb86b10dfa4614177806f01e20d9c3e58509144e02ac7204269804a0784517865b212a2794134892d02a300940968a390cda10fc220826d1fc223c4980898302a203043e2874b018614da136c883004a4c944c1840f089633e44de426980320fb4012812d147207b42f7810f130619f4134881d10c6220c3658325144e0f149748749085e275c17789bc84d319b4221843f088223c446185b502761f142d980c30f2242ac29b41e1804a0e2c1c0839713ca27c448e892c825b04b433c80250fb23d741e9841d084e282c4eb82690ea60782134c0250f9e197c51387cd0032009439380350d6626f20f0c02503c228d400c812d0cf21f6420e8a0b211227c47ae87811ef227943ab807e83c304b433c87d907be0f4c7ae85590cb64c643ab80e8825b00943cf89f10f36078451a82690ea6041c09689e5080201fc39e87cc825b006432683f1060a1e0c1bd8115251e04b2134c02503c228d4012867920fe282c3cf89f10f2a1e6c00c87db07a602247bf87cd020e1e043c58f7913c907863ca879b0cb602243e5806f02db1d4c7bf415f8f3e1f72096c019087a110c08a857880e7043c1c890028033006403987a7000101ce012816d003201cc51a85f7125a257496e81192626408c2f18a390cc609a420385f3143206bc21e843f0f2a263479a84770b9602740104073804a05b44ae801900e628e42f7826c80e700940b6895d254a4224012816d12ba197409c816d004a257496e802502da24b40af898313e20e1409e80190bfa286433c895d035e19742ac86410bba10f421f812d0766078403984771e49078633c800f09d641142eb8eed08b6041a0afc16d004a006449685fd143219e44ae81af0cba1564320827302be001c05081e084e719e4848426da54a24b2134c02502da)) (q (ReplayFast.packedGroup 6 0xcce1ae92f0865f054421481c502da04ac844873d004a115c1978cb10a7a32da197c3330a7a0cba199cb1708b232220a8c7df06d60ccc6208a7d16ba191c8448c35082605421b5c7df21120dac20a83330962120464385fb027a12b4744448186d60ccc24084b082a317ec0a844818bf6191c84484150cd63a24342813d11b63f84240436b86662e04258908916ea104432385fb070a05b41b592f1254e28ec36b8b4d0656041c14384770f0e3d743428b6b07661d8c46d830507de35cc6ba881086d717ec3238abf08ee1a144dd88dd16d6201c1b58d17169912c65508a530cf219ac323816d1546421406784e11fc2338c46d879b0f2a1a1404481e127e512be5509087190d12b63248b39049e2c52255cabf1ac62daa240cb75210a322223bc6690cd62e0a238cd171ac62fc2235d40b160d0cce3ef833288bb1a14470880508b702a4178828c866710a40b69089246e04ac3cd873d03c24fcc22b833288b30984635445788021e2c3e6445597c602a46204453870229ea149c4eb052511460768db484130824371803d04f904d609a809b04fd014e14480528457021438a822a8627154c3b940578486015a166c3130599110e8308d0d057511063a291f4887f4994862443d8e260152138c2710d260ae221dc41720d909e68678278869f1f443e6865b260505e6208817884570eb414040538456014c1a783e4805700ac9ac872726d5014e188822d00a510e60658b4083bb055c0ee42c78d9e4b8a08ecf9723d63eaa010c11d0041015e16383491082015a21ac06300ce49ea0adc5450a9631d2043c15b010d040651b8100811b09f4a1e9046802f005c00493c3011905fe797833e82ef05dc6d5416b82d636ac6da817f1b7900ee1449299011600ec9b444339eea475a1fac0c70196295a1f0c66b105207ca13cc74906d609e2195c16d020e01543ab8f5c84f30dc43ef82e90d66112c32d92170e864a9c202867f211209e419c80db07c239ec2a98609079a0b74195882b100e17c46588c6d088a2c6213cd237231e09e408343e182e20ecc73a43d589c2033c67143cf9a7243421e6c0db067239f21e0c0db1cf60ce61e0833917050f0606480cb16b90dc633c92e886d71acc1aec16d047a01fa1acc54b16510d5e32481a90cd2339c05384e122ca0f0c2b488ce869b1e7c1b6415f8cf2057a1a3c6490c8a2c6219cc0c718850cde1ee917486670c7c2e49114865f2c546348261190d0cb67c083491f550c7e1d981711e510c7639080a109d905c618f817106390cae0f98c4321b630d218fc171063d0ca63358b90863f0e5c1c58a88863b2a541c88c5e862f0e145df42d585aa42b426d430f800e04d413f4021815a0082185c74320310ba62a2854b195d0b762f88b8485b319143238b9285af152c5c842cd946e0f92165d0cf01290ade04a83fb083610cc35987430e920884915923701821bf4837875320ba1f1406682798dbe4cc2110c09507f649b4331809525ba4bc481886b7013606bc1fd8b8d09ad07e65ef82fb184905d60668ce482331d8c74a410b9566337455b409582ea4ae40ba9273012a07b405e8627056605d493986550182008c47c409582ea0254072d2e1254a091a04ac17524e6189c08c809503f2036c20381db0442039413c83b31d1d0396978878d02ea19d40724095a4e6342c08592dd02d2063c04a422182ea101c9398cb3181602a465c81c5170e0adc1108118856f0324338853f0ade102408142998712043c397427b871633dc8218807078a4d7a13cc39707162a420bac175198209e466d827b1742103c85d8fe1110604946418749272a309213dccdb04f648ac62e427b81961d246128125190603043a5838b03d509e60ba8cc119ae336c29f8279166e029c9c0881d10463f844028f6518ba48ac14c427999b614fc0e28ba1081e28ec33880c9184a0bf4054856e82eb09e43a492a902a60f4c1eb82b704f61f7c58d8c0b170e32e432482af0a8a032440e89071fc205d486d8bcb19161d6c95a42b7a456054c3a4827b8fbe2c6c605827b188d09e63ef82788567036c0fc8dde85633f449c0427985662e1c33582b119662c6c053854b04f20adc05e8c0b1c1a0abc49e881d1046201c6238fe111ba33943ad86851972154c7bf85dd0192436c2268711019a322a15bc66b0a96112c316865b25d2311c0f98fe111b632f434242b399660ac458d922b018232e4623874b0eae1d4c33486b50196302c50386b307e201fc63742b18fbe4a9c399873d0e4e198c2258cb3181602a40e28b870cd632e46b480c9114e3f8447890db2752322c3a5811a853f17c461041efa02e004c36f84050e8240640208289036207bc21291e9279a33d43bc809f0e76015214ec80727010a669808ba0804302c4010427b8d6a32e2084c77b0212158a13cc6490c8e2cb2139c079071a061a136c78302264f52132c2fb15a505d617f82fb181504660ba811884c30c141bd904282332fb417b8c0a8087053408c8042837f0fc40df425f9eea42fa12dc71304c24c7a08fc403023d0636335818c84ab4b0c32042518cd232e2124c791003d07e60fc8b6701962e6211bd121055d07b60f680a9014e2b9a0f6cc19014a2cb20e8c23703a21e444178fe112ea215c441874b03d908de207837f027a0744417882d1fc2215c438888304c9000e0018834843b) (ReplayFast.packedGroup 6 0x222480887c4866b10143e9863b07550ca674c82b6861f37548d08dd2856f1bfc82482e685672a6c1c08aa284e7114c53e41658152029c51f40bb848200d40a8867f003e071409a816708ae17a405d816512a63b92124c3691961059601a8241026a07140a8801f08ae02ec0b38170826b4a9c39e8a3b0cc605b420381af084610ec279830e803f090401a8151083a0c6415990cf25e21e0409a8167066a02ec0b685e906520d7c30e864504922de45b78b5105b21e4c1c2830507de079c2db8757118a2334461801f10ca206c43a89010e0a1c0c1918273030e50a47c183550f822264361841102c9092615b816d192a325c06481e720fa1d5c124435f817617a4194835f17222de45b78b510a8a1e4c1c2830507de1a1446d88dd11be21b443288190fd63e0c1aa8323030e50a43e084110d8609321afc5e906be104c7448e310a8a31d21afc5e9192a4e7c2a28828826b0e6c09a4241a5aa00d40a884bb04820d7c214867d245650fc88a435f82a202542f480350cfe059c05d8ee512a612b2120c15125aa00d425d80950bd219fc0b68241018248dc915918f079a1d5c3cb93c324ca022409781e10c2a0d7a120d2d502a200d425d867f02da02542f4864908e204fc25e8241080242544a9843b06120d8477244bd8bd2199c40e88071fc223749f482e90d0912ee3ef8b14895b192422b85e90902050409484ab8fbe31a2240c7df190d0d7e1af8ec486c343d44c48361019a424c66542418fbe0902238c7df1701115e3ef8cb2836706cc91b412986f204a46b140bb828204fc5bc409b813602ea21dc16d03020b2e34f82ca826b198c20384f302690f360b680c1246e1d5c1cec797019a022422b435f821e044463b42cb8eae046a15bc4130f26209214ac0a517fd09062718b1483870e241f4842e806b1f7c01a41ad90aa43aa0becfe302f30fac206839c82ab1d2c25d414f863a463a094c10f144900d60aa80c10eae1d4c91592370cfa10a401a87430d6610140dd81e10eea1e3c094932f0dbe0ae201ac15102aa00d42fd81c5246e1e4406087570ea648ac323817d0f46053c20081c30cce05e429e868511b62374436880708e211ac0d68afa82f3310c58b8c6b02f232220bec5fb0c8e1e5c066808903c2115c0e18667048214f434288dd100e22f42388afb02fa2c62120cb1718d632dc2aa8212838732e433484bc830b061458b403581821d5c91b8151006a0fec0d9c7a3029f03043a9922b246e10a40d887750efa1acc1f2829521d213c201ac14f0bd2199c18c8151246e00d406087570ea61d2c915867d0c8e19fc3cb80cd07f608ec04481c309924e4c30a84570da21b7c099854b0d0a236c47881b3017a12b44df848101220d7c12041b386324abc863836124ca1f120a7c31901821d5c91592370cfa054433f82b7017a0fec11d854b03da2acc30a8e570ec638eca15814f272641720aac64702a219fc96a80950cce17a417481b30d0a0b2c974862d11ba201c46d8fe119ca05b40ba879d09e61cf40c0840703c205549cf84aa8597059c27e8ee512a605c20d9c15125aa02542f486670cfe191c174868511b623847f0880509d62d745c1845b079a2d344a98a3b09c904d6953873d02da28ec1fc81af083a046c3ab81b303ce022421d8295000e04d2159c221059602f40f6901d05650c3e08d8757036603a4044906d23460c3c14a417182e20ecc76e44fd828204fc5ba4179828205e20aac8dd117a201c46d8b1702aa32da06ac53d01a912f658d8c6f097a32e227cc3fb25d218b427944e591b623747f08807095633bc20a8aef1ac630a2210c4e50d09014e210840303620a2402944f596d62afc23f8b8489e705b40ba873d0fa113c68ad87c4825319f4214812889d70ce46b343bb8776339a1e1cff517f506ee359816d246e030437e807e835b05043c988591f0610445774155835215540aa81bb02220f0a0bec78325e902be37e81ac815b0f2c190405380a641b439f80af013e4e1a029c2890842100c0d79019057602b402983e505c6034c0be43c38ae60f0c27844e58a7a32e2194c6690651138e6b18c6889bf0fac1f68ae089b317c419744d78cb64c740124303860607d484644d3870a0fbc182811326fd0a4618e829109d9132636c86dd285505461b88150895f04cc6f8436b81522b6a148c29105c9054696a81508483394c6fc8e1f1c5a396472586f3091209041b544ad895a23744708807100a12bc68b8d85159d11762a5866908b9131668b80ab22f1130e3348684898314f4a1644bd8a7a136225dc66b12bd0b7e0d482df25f512de3318138896b02a4a0d44b187222612257cad703762faa256c0a701522b5a240c0a701522b8a136c39704d900a621480288667199c199402188060082039c3f100e508d62fb823486171014185445984f20b2a1e8c06123250dae3608e9a86bb0fac1e843338c8a15d208bc031022d0cbe324868481bb101c06e431fa84e2bfa186c16d0802060403f862f0f9a1cf40448107061905463ef8150830b345c6034181880201fc3e7415182a20cbc844847721be06045c08caf190e12bc2fd8541027a0e144168ca510320614199831f19610cce0888113162a0ccc634418188ee42242a3853d1706329c0c08c89210e04f41c2882d103206141ae8cb7063f4254300831e86bb04440898b1718d6))) (q (q (ReplayFast.packedGroup 6 0x14f451e8333021a0b9c13f93e321ad135e0a884e509ae29220c6c667031904b6096832e861f375418791a1128a376a0bbc4252596077a0b9c17302ed13ae18a922b03a913661f9864903791316362871928621ca20ead25b03a90b361f984c483ab1f7c0ea811f0016294c105d095073a2a941b48a9483ab4dd405d411f88b2047c1d482cd023e010c00592ab03aa02ec26c820a89cb090455544d9927a29d222bc2f1120d108617890ea859b047c1d482cc8347049c0d142cd823e4aac0a8420b806a296a0eac0bb1555047e3ef811f0c8e08f4021800b170e19ac84a8cbd04163f8446d8420823f08f49ba8456815f17c458c4043815e010c5f087df219e30a2021c0af0fbe30a40218aeb0c920abc40388dd059a30c409c800b015e2d6c335865f0cb630ac617854b09b1010e05787df18520fec0058b5b00860724617811f06d2422c613411f815e1f7c6148663027230c2057c0430752002c11e80af212a1f7c6238c4506d20e7461a40af8fbe2d72021c0af0086007c53c40af80861f7c61440438016010c00f8a4f212a0e7411e8a8314f60da4542401fa556007a021d3750fbe047a005c0430fbe02bc61490cf0fbe010c00580af1852347c6188be103aa2bac32482af100e2374166c5e7097a30b20eac7df008602bc18c8c28825b22dc157411f94fa00d4620400b8cfa010c08f8319036629e40058240823f010c3ef81b31851010e057812d03aa1f7c02184590cce03043a5844915f631ac32485e7080a460427284e118d1010e33e84290362047c20180431fde34e41669236825b075405787df038a04b427841d589d602bc3ef81c508b2199c060874b09fa2a2c52086490bce07545478a8d09c2139227ec1c50e920902275c0af038a13ac0e2867d015e1f7c120800b09e32fc457d86b518d513ae5348a410d6a2a3a0ddd265216d02be0dd80ae89cb139445884bc89cb1514065853289c7458c3b644dd8bce505a196c32d1ddd135e68b8a74815f10040b680ae86b315141ac44c18982345a264c5df0d09130e3a581ea897b151426144bb881e258a16dc1b10852030491b918f05b6445225bc30508221f8428f44ad883e1d6c9dc83e305c90d8e207835e85b70b6c1b14469808e1192229c4dd08d104163198639020a4ca221dc64f21190fd60008ec50f563b1a085c16f02150cd632d8334857f0af415f86df07ba43520d9c39d0802030411e875703650f6e672875b04e61c1417343cd8e8205b495481e107a61d5c3eb86f70ed10ef632d87cb0ede1e243c2809e86430adc82a42efa132046a154c16d246e030437e81e0854b05b416582ee825b04b48c7410b8bde042a14dc40b07d610bc14d888484d30a9413487370e8e1e1404f811a853706a4087830505350a963ae826903c21e243af811a8537219440381bd03720c841928621054a0a6c154437d906243aa195c66f0ce2336a159c38b0565089e1cb822686530e2480381c2861b0ef41be4105820a1f62139c16d19ca4ba4316805882571384139410782da041a057c23d015d041e194832b0256041c3c283da85df05b40f0806f0e7a0bbc044417d82fa4212057c1b1231e10a491b80c121d202ba11ec23d06190e760b6843b21ea1e741ce435f87da0d7a1b0d255250624ba05bc0b72056495205bc115016d0d2e7f0834a816f1e0c05b43298c06156426b42ef819a469a16fc5550bc6084a159c39517790ac61fa8a810192293a026c62700990a76325900084e719b497641038802040a0d6c6710359007600e805f05bd007616f92730039071e14e8884835b1d2c76a4181819a33f200ec2df0c4e00720b2c32908f1013ea0690750ee5011604487d0803b0b7c0228a7f154229bc177804f148a02f400e404f838a04d41258a55153208848318fe111060e040bc4045808a29b453e80a905e2059417880a90cea071409a84070496294c54a810304421054063866f0ade15241b480b5005e2a92022c04514ce4fc4054804f02cb02f4702404f838a04d41258a4f14f608842078ff51fc2220c1398cf8808b0114060874b0eae1d4c026804f02ca29c451f82f70561013e02786550301013e177840d009e116c06581ad0ffd013e5238a8f07163452026c0c1246e10a40d886750cae01346858551265e44548c781c70b920c7402740458566293417b8361026a092c5358221008a0da4534909514e50ace17782b306c302f40b28e0485670d8497285390aa20acc04a824b849e092a159d063105e3f843f6888302f204d433782b312061384067936686c30bbc1f5840d026a4a9c0548a510e4e0e049ae92ee86bf4a341c3915685bf0d7c867835f203a0f3453b8a87050e0d8452e835f05e2114c54e830508222ab405483ef0632292c05e864f1a060b7a229c35f07f60fbc556939314ca07dc055831914950d8653b835f155a0d841e6c12515250d8654383ef06c22a747188ab7150e105425b8ab119c2292a055c0ab2162345a1d5c40d06ea0c144d7817886bf0f3491583cd155229741af8a5d0eb6107c1d582891a1e0c2a1d5c40f024a2a4c1c58a7719f2220c7f083aa879b2ab40928a9315520fa4543840d07160bdc2178885100e111452588831fc20f340e28a5c879b2aa420683aba1762ac21afca9d06e20d7c55b4361826a292c5588f1f1a2d0d7e71883691526425455a43558276) (ReplayFast.packedGroup 6 0x38c480e8aec82470c54012812b2556048a09cc5471af9048e324866b1c62179c14a81bf100e237425e86850a96325206ac025257e19ac9b0882b100e0c54012812b003e4aac09180d509ad04ae13c841c824719ac9b0882f10ae20ac4038415018e009495580d502320d640918139258e041c321874b07c21084278412383da07c457341198c9206fc22282af251a07b40838c1681ab04643358e310bce2c3406a8b0a823319ac9b0882b100e19240df8e31052902ee012801f0cfe422415284f901b602ec55982b10c2a39f205dd2cf004902be25a80af037e2b1455c845d158502be4118807100a237410082d70d0900d62f3812c8067179c1f04025862a1f7c019922b038a030491b86fd0176025484487950112009401a8c4515de098461a4035862a1f7c01980bb012a030491b86fd0f2a022401281c5231e1164915926521c6030c0b68429095a0c54174803502320ccc05782f1124104661a38685097a188c65b8213162d02ee06092370b4a02ec1528513230a053a05dd22b038a02ec29e8aee817707142d281190a0a169417480ba823316949159237085219f40b684050d661d0c08c8019231e1b7c1e740bb868e094401a86850a62177c28086b5163100d646e88e1100e201426c818515ba116c58a4033806605b401a875b25d205d4316873d12ca1daa01ac03321121f7c1528cbd031a025401a83470176048c62282df15dd048e9b083e110560ba42a288070e92301c1578b1681770c5427a8783170900d601990890fbe0a9465e809502a628ec1748b39025600d45ae403380661f7c05d809508b20dc45f18b5d186a310c86d882b100e22a41578aef254e054c39384551ad2310205dc7df08ee00cc18a85a509d202ec672918502461d041b387750f461bdc04b4123862a1f7c01980bb0a5e03740f08647024611ac147c5e70979048e3ef8315006602ec29780dd03c2169495385e70e4e048a0f0ce310901048e2a2864709c21a1446d88dd1fc222a495d83c281bb15145c08b4d0bce191c26080a90d0a2afc46e8511254d02ee5ae8e31186902ae9529302806b199c1628b81175a2d342f3854b0c8e0fbc14380a9025a1a1455f88dd20ae4a9a019c2c50fbe0ce423b8033012a116401a815325521d041e98025225a02ac3a59361082a20ac417880710ae10842a040358066116404a82c50fbe0ce406d803505d2041c59c80bb07c20ccc49e84e481770c540558bad01b900ce16287df0672036c0b683150cfe169427480bb0a8a13bc3a083671d020f042a684dd1cfa184c2c685910aca078473b8e650eae00cc2628e8281770c543ef84e90b4a0b1419c80db08ee0ba405d83c905ca13f49b084b7105622a40918e31051d048e95381230e4e09fc05181f11ad2301227ecb81169a179c323845c89d314ec5c143c98b4a1f7c0b68315147610143a1844b069e07843218cbd079202aa172cb3909d20b9429b8501127a13f2172cb39170a2e041728b4c89d32ce45c185310a6d12b61b3807109d240b20a7c6fd0cfa06c40b6865b029e03c208cc6b30e861dd41a787a281bb19e40b692f1254e4c0c06e81191eb90dae165816d0cc6101c95380590232164a172c5df08b90a3e05e8ddf052a0daa12dc2cb044a0e9417284ad051e096a2aac3e9070e0bfc21743c985d214da095c6670d0a236c7f081ab06720f840eb8c45188631041e4812a826f0fa41c381368a930fa499945478e4e0d3a17cc31d0c8102ae5ba8abf04c22e1201cc2f9007207dc1e380aa806b054455380351965150656e928d181113261a38667157e2c6423584c8898319242604129828204a229ecc4505be010a29dcc891c6231aa177c42302da1f6c177811b0c5a1cf43e545378cce1a1446d8fe11fea321c61a80d5191111ae46d88dd1fc2201c7fa846a896f2a2c25b8a7c81ab191c06a441d883a0fec2d087430d6618b41a786ac896f29b425b8a948a6332e42ef8cb68a5f10143a1852d869e09ca18fc647063e374219ac7430669067e0cf8fda83d307dc0f44529881e10ba055c3f30155149e3388ed48497054c125401f82de007a082c3d902090cae335832a85971aa416540bb82de02ea292c0431865075618a81d4823f0c5408f403589de00d2120c16f048109ee1f6827a8a4710149dd42478ba2091a290c6490c8e2b8228fd01d00850dae1b58b0a8547147c9fc82a31c49147e7b98fc71f35068e0d181a48a330e3c0fb82fb1a35145e333866b170d098e85d8c14815b02b415341e985f60e3c1314003806607a400181a6896f06ac0a284b68a2b19243238ac289b31364604928d17e1136668b84d91962045463443db84360f5c1ed446b88d6321a0c2c185195d144e3a082a8896f1044182866706f6179c3c984b706a618a443945119152145a286c3ed05fa09ea285c3a525d5141621491150cfa06c432f922b06ce13a448642518cce09421f1c3e30e4908de11b90628a0330242ef8c0a853f179c14f43c38786302a27eccb30bbe32c2278c5f115c912d625a93fb16a113ae0c9911489cb17c465843338be2302214ac0a70529082e105831503aa409418a81d52016082e18a81d525d218b46729375017613ac200909504e61f443e787050e4e1e0419984e5203a1f7c10544e582a22aac53a8aaf1afa088452443338eb602ec0a88a55149a296452d8a571afa)) (q (ReplayFast.packedGroup 6 0x2945d341cd9e22114470341cb87a6470a0e4d22b24c906fe13b83b082af055c1a6409b8086088404d9022835f143c91041a180164a720c7c00b18e21e0c65f40ef9b8e3e2c0778e32813719e4127809a830b002c60693db18e1056e005918882ab002c9e9414580164c3209cc00b056631c41c78bcc825b002c65682f7189d04ae0058cad071631ca090c00b26024d8462c404385d6010a08fc61110bd02ae3ad842704b5026e33181af25e24a9c9818509023d010e021840704e602ac978404381ca010c04d81250a49026e0e280430242026c005812b03920bac640412b825a04940058c6516e64d443c9830d01b90486021812b013728ec02181af02720ffc090830906620e7c8d491b10e3e4b14103809a8273002c5fc8b7320c6054c4178c7b100a116c63f412d80160bac638412b824a002c632836916e504960058124823f1ddc0444029a22a463c7698029031e02648094043838a010a057c2f1180901fe00580c9018e3162021c0af00fe010c0058b691c6230f451d815317de314c06d8c5905fa14fc064836a81bb0bdc206916d20c501fe03f80af862a091a03fc043001602bc51d815316b22e5497892a701521e0439392ef109e22fc00592a525ba01fc5cf40af85ee10341f490631fc2220c9a6404382a64afc18a92a70e4e28ec02192a52046028c123800b196a312465f8c0d0a7e138432583ef05e20a1c27f407f821a0a72021c315048e00d60058cba80670ea40df400d85120ff44a4800d057100961c8923c803f41643b6400b8fbe002c0128139003e2dac9ba823d0802025428b803319ca1d6c21382730e0a2e0c81080dc8067007c0218139001600945b5823d012a42549ba84710a960e7416c851705ba1a140a288db11ba00cc51d82e4806722a40128139003e2dac84a8b85157e0d5c5c140258272007c0b6802504f2112c35987430e920254316864325d2010c01a807f0eae1f5437b87690a7200ca01ac12b0341009609c803526ea00943ef82e8804b02bc01a8ce506e20e74105909526ea1e441758139012a047c2f380250fbe2fea08fc139012a179c33581cf027204b43ef84c8806b04e40578371012a4ba43168ce50f22007c0aa81cb0342056c0548035080e4a9c27987270bce00940c28c62806b05540e580af003e056c09c8371012a00d408f41cb82aa04e40578371012a1d6c00f8153023e0abc40e8fe11fea072c29c854505de318a0e5c153023e055409c80af06e200d404a411f8272007c0e540af8272007c02181cd26ea425411e839d023e0754057812104fe028c0f081f10d7230241b48bfa815f04e405781e18a9612043ef8248815f37440f98fe111b619ac0578685046e0a7a0e6c01f008607cc41588070272055449e82af0342054c0e5c7df15f5068609c801f0955055609c801f0fbe2fc201ac66b006904e695f801f2556090409c820b1482433c80e8a8f14d21ad402141398752002c00f813902aa433c5a441558272007c28f92ab003e056c0d085e708b22fdc5fa8bf302aa4b1a0d0c1f31fc2236c33583e1065e0c7c290413980160fec955801f02722af45b88b6f0d6a35f402187270a5904e6955801f02b60fec0d081cb00860dc41398c79160604e463e41cb85e2031c49e892115fd068633592ab003e056c1fd81cb008609cc1a78727006a2c0457f85e70341072e11b893d15fd002e00f922b001506fe94092d307ba148a0d0c0a90309063695b8c04830b191c6b482330979054632d83bd0f96154c3c487850e2a025a0a7c0a51269051e1ba8548828b20744038fe111ba07cc5ce86848257152c0194123a1e2490c0e64119850e4962012c413028a0092083cfd3037d035620980bb87e23382012c8250c3a3a2200fc01f004a0c541fd82db0cfa08ec95583fb018248dc37e922b063209e404886b30e8641bc15f843f0f8902be6e883e10bbe3e7449e8ae4803f009495f80252556007c06a80af028e0c5405d812b0a2a04645648ac515722b0c1b881071576508c22e4119862a009405d812b01aa4aac25a8515003e02bc0a381bf0232208c410880710a2219c46e814f024612f20a7cb6306e22e62091c0250f6217c4091414782a2296a091c3fb02460dc40838b6482472d5c5b3851925a22d0a08cc02501760c5409580d502324aac25a8515015e007c130812314ae2e640838b9682470dec2088305037e201c46e882110ce208c402881d10da0fc42a284bd019608043d387b10bf203dc17a8353064a051c95940af81aa0c5401280bb02564afc95580af0246407455d4123896a145433381bf100e23741478b910bce152c19740af896a1454057812315722b0c2f3845c824706fc45b828e815f14543338b530bce0bc4057411996961ad45bd40d5804a4afc05d80d5004a007c95581230232054480e8a848233048c06a866b062a009409592ab07f604641ac814f06e24b1c5768af515e61d2c064896b21b5053e0f68b0f16622b9c57b841325a209947b341198246035418a8025025600949558119100e23744108867103a21b47f0882307e219240b6814f06e24b1c083874b030a436c1308c54830b30e41078c3a829f19ac955831503da072c34285dd0f4e1ec42fc87bd0be2053c182841321b64acc1a88cc903420864115414fa556328464e8c991922079c064870d0899048e06a80250246) (ReplayFast.packedGroup 6 0xf041e193fb07e611149308d03103a04642564039a55606dc05e816f00721174235831f052a1114327810f07e2208c4108805115a219c11d90711ee2116c393829f08ee50ac04881510f020dcc0998327054237d201cc1b7255600e41ab82e9088a11043278823104222b443380730f0250ac3939071061100e619192ab06a6345c411880525560d4c105845b00710c8e1f992ab036e13cc05e83fb02de0c141bc810f0372208443383250f021f3c32d84ae842b0c341e483bd07820f0c256828705e202a41f792a725e24b7418283790e4e1e0408692a082c74b5410a813d02de0c8c26481cf024a05c41d9816300fe39d2191c16f039e0dc40b3812502e108560b78455024a11ac1d983230a5e08ec10a831e864704942358389039e11dc063933c856f043c0528ebd22d23812155c125088a0d1a153c12507690996270853f09f507a615b847c8383414c82a41858266160492840ad815a0e441c782da815b0b641cc8350802b04e404d801505b20d1c139941d081e10341de8039a456149200ac185013604e4056803904a20bf405487810f06099400a865b05561c9c3e54185813604e4056803904a207dc1f78185109e21344338885038100564268885109e219c04d8139015a00e412881f707de00540e0c323078a33e200ac84f1092026c09c80ad007213bc14b80bd0152026c12881f7052e07a413c860f002a1ec470f4185813604e4056803904a207dc17e83ef01520aac1538727078e155444288651a361e0c132865b038100e617e80391a2a103c20682af24560b5a056c09b04fe193c05684f510a502b614b809b028a0614054813904fe193c0568115080e0a741f782ab054e1c9c1e5865b0c9e0fbc0e0832310d213d67eb92fa83831e043e540ad87de02b40e044f38152029413b4253852e11040528b1e808f011c129418d888206340528b14808f16640238fe689e3394c7e184f71f6110f6387843c89d3149417b8346897f1d241a9411182220d32220c0a70152070a0a7c1d7096e053c16b41d785e2075a175c2eb01350f360de864d08990ed61a3827f08aa098420341bd87da4e040de8353022a113218bc36b04664b0422e42d3903e15220e9c1d3263604da14cc251014e093a147c4bf22e509b61cb8316843b16f49ff41e59a6a45c44ba41e387da0a620e1c3b515ba0f3455c80c10e96078c51f828f0cee1d6c0d98ad715c62b6420682f70196070c441888511122154432880505a608741e58adf04da00bc57241e3879a2ae4214828f0cee06c493592ff03ca078c0a68d13018248dc37e92c30f461dd41b3865505f10f361e68ad9212a0e7411e8ae515b60da457343cd876a2b74147862715ae0bdc20783e9071610bc4418fe126022b8a1dac05f051d02b6411882110a2219c0564157821e4e6c0ab437d9d7e36d4504920a86371054063837d20c505ee4c98dad02f63ae2180c54f0ee50ace04d82c10769075e17a82b8831f0b5c065823682af0c1408793ae819f082c1de80cf0a4904e6274813909ea0dea09cc125027214040c784d7211202541658139013613c415980ab09e614240eb82f707da032c18d8157088204ac23c846d06010c6e425881d0ffe02941438cf7054e06e407c831b0a720f341a6418f89ae422404a8139056602ac2798fe120c64c940c7450985ee0fb40538ce71046201414685018716082a0ebc38b06a5063e1c583bc82af0e2c1ab413989ae4c9426b8125013609fc1a3813906e60ea428088af02ae1e7c0c78407044a000494682130f5a207420a80c70b363f8431181d68a03135c092809b04fe0d1c1eec4fd07b913fe06d939689fb0b7c152840689af049426b44f5871604941a844f387161492278c38b04e513a61cb8391024a0d1a266c4cd007a119a272c67324a513760b781b7274d002e00592bc8567002c159401d801600720fcc00b03f10566005815886ef002c1bb44d980164eaa26bc00b26a11326005932286cb002c1b244c5801644c2260c00b24cd12f60058a76896f002c5f744ad80162da2255c00b150d12060058cd288ef002c61e447180162c42235c00b18c911760058c9a88b3002c649445580163232228c00b199911360058cd4887f002c5cf442180162ad220ec00b1945101e0058cbe87ff002c62d43fd8016333a1f0c00b166d0f760058cc0879f002c5c743c980162b2a1e1c00b17290f060058b7c877b002c5b943a980162e221bdc00b15510dae0058cb486b3002c656435780162fe21a9c00b18f50d460058a92869b002c6404347801631c2199c00b156d0cc60058a9c865f002c525431f80163002186c00b16b10c260058c1e85d3002c60d42e58016303216ec00b18450b6e0058a6485b3002c5de42d780162ee215cc00b17550abe0058b44853f002c5e3429d80162f32147c00b15d109fe0058b1c84f3002c593427780162cba139c00b160909960058b3484b7002c5ee425180162b52127c00b17ad09260058bd2848f002c59942418016336211dc00b193d08de0058bda8467002c629422b80162be210cc00b18b1084e0058c48841f002c5cd420b801631fa103c00b198d08060058c7283ff002c62741f38016304a0e8c37f027a103c17b80c703a107c62f281fe83db1cfc9e540498cea1a44024868e83cf3dd442e41e187da455c0da41d583aa2b340548ad083ab)))) (q (q (q (ReplayFast.packedGroup 6 0x2cac0528c1682e7264c0b9817a843f0b64128847f04b5083e099800b041d084631b868c841f007475f811182220e4c1c6834682230a741c482d88017002c1978351022a1082005c00b022209ca103c45309a907d6129933483df4e04403888507da103c21581ef02c60e042178cf9025a0bdc0df41ef87da103c6708c4d270220747f0842b20c6422404a41eb87da10ac1038c4b05ee031c33a9273181e0a1c0f181632112218404a874b0635078e2078381069641420ecc3cb205d06fe9398be4829b09e40a6805f1625053613c814d07020e2c0b1825715f905360a68ac104f2189c9398af1038605f4590414d84f2053413c86770caa1a340df8163260a0a9430b41bf84f219dc32a868d1eda290c58981bf164642542ff8afd164a1e4c20c821f05fa070a0dfc27914862c4c939840b070a09e433b86550d1e070c67c888510ca134c57e84010fa21d8c060414d8cea06fc56081b11462463c88a92370182344c95c831d029a4b0c32a8640837f189c5788b21037e4ae458f41bfa10a20bc402927308b6070a0b1c163190a017c22c41a189c2149a0b1c4590caa10ac2258bfd07d60bf40d08b0902c6071454b890304962ddc25d8c908343116432a844b17fa189c61b828705fa3fcc0d08c8f1a2a0b349518c60834311642a792df08b1058e0728458828f11946f5846281d309cc2388e310791023637b906a8073094416c82370176093a019d301048d004e01c8013003a4dd400e92ab06f600cc17e8749097900ce00e92ab06f60cc41a883752019004e046814701d200cc0468147024a03a451d80410026131414485228083006c1a383ed04e5006e1f483f104fd004e046814701d2049451d801306ee0b6414f824f04a20a741698ce6802702340a3812506ee03a451d874300260af41858163215a08c41d88f8d1f0e13dc18b401386ee1d0c2028f750082004c15d822f05164d941d8801a8083101402093e682c70ec471940e9824a058c0d0809b06ee05140748155017a06a40df8935237648fc1088d8e837f0b9418f82e90386102c8ab9380834304940d082e906ae055c0e1831f07f64324186841301760c220d0c12502ae058c17d821482c7049415c824f002a055c12883fb053e0b6486482af082602ec11b4157856602420aac353002a0d5a0a3c08d0cbe4aac092837708960ec40a28f1081ab0abc9808236811b023406a80ce81d3055413f83f1068d035695483d325fe144c28240cf811a4aac092809b0e82033c09c83db01864f8c1b3874921c63fdc19d8371063e0c341ab81d90129033e0468749011a4aac0ad80b781b639cc03fc07f016e12b2046c2eb011902de065820e811b051c09292d3011a02dc185821503420e3c06784c105fa0c3417483090176070a067c3a906d600d406a827e816f04940ab80db09b204940d48d031bbe01fc067829507820c341d584ac811b051c0b192d3024a028c05e8f75217e1d0c0f1808d010a06fc189408d824a10143a1834f02da03a41da86b3089618b492f85390aa61c54925808d040a01543ba800103d607bc03f83c1079202dc21f41ef8f4a39fa0f5c3bd06a6082c1ea852483c702f40b4c1250a5d058e96981631eea42fc09c8e751e2203ac0738f27250e36d20b1c1630616036c8ec9287272d058e96984d702a1055e202874308961acc316865b057d054605e81a91c0d051e0a88157062a026c0a3836b006a0a9c13f80a70556208c456939d0e4e0aa20a3c139245603043a5814708ba09dc240823304c2032c22681eb0cb61064174414781821d5c915867d02da0c540a380a3088210143a186b301d20afa0a3c14708e208ec23b864f0a7e0bdc0658106828f48dc3c88169028e058c442853f100e4e04123416985ee056c115840504c203a41ff4163828e0d543b8415782a204941a9820b068e026c13980a72702208c91588050a4a13a4146415187f6407a039c1cb05c500e601c8163064601cc331844b078e05441c4812502de0ecc0a981691ce9054609281c5077901ce039803902c604940a8815703c609cc1de835708d60dfc20581e11a2a0d34289835283c7055c0f783c108e20c7c05281e324560b3a0f7c15703de0f240fa800b0a2608520fac305081604940aa83290f020d9c10a41ef82ae051c4438819110a201c20583890536078c08781e12702028c16e82e90e82146c01282a082af05bc09282e504fe0adc1a3415183de1d0c092815104e60ef4235837f08160784154834c82a304941c4816f201901ce01c816307de0fcc0f782f702a201cc1e0922b08ed054609283bd245613a2039c40b0e86101403981f502ae05441e44073860a102c3a1840500260aec039822a83df1d0c202812508aa0ea413f834706f20c140f782130822055c0fa82bb00e70a149df844700e5055e182837907e24ef48e2815683df07bc009836b03ea10ea1f9c15b07e648ac1d443f385fa48ac18643ef94760f1c17e81c506190f1e0e283a8871f0d1c17e8356864700e40b1816f024a030c26483b31e22463c1ed83a905ee12b2150c27906b2056422c829b03e50a5601a80cb0425068622a82fd063d05160d08144842b02f470281a9888213cc1744039824a433c01c4119861a0c640e140398072058c7b6811882a348ac1154119a556407410a403982c64aac1fd81a9036e02f401c830d077a) (ReplayFast.packedGroup 6 0x154403d909a838f10fc3138b65081a0bdc56383ed257210bc0e38b9283bb10fc0728ac7043e2e4c9c08823100a49cc25a81dd0421087e95c843e83bb10fc17b81dc8423189c5b2828d172d07763138b6480bf017c21f4109a22a030491b918f02120be20dec1bd1e8a3d3c0f58f3a837b06f4100824d1e6906f67a181ef1e7100e601c819d1a95065e73e8e7903d639da0c8c0c9025b01bc73c40f7814e032429f80f70ffe20047f08807077642ea01ec03d08c619442ce41218c62084208acc4505ea2f2201cc191222a0dcc0c88013073e0e8c01c809b008204541a383bd05fe06f208ac013073e0e8c04d812104fe0f741cf83a3013609fc0ce8197115e07743cf8407107604541fa412180260e7c1d1809b06e6064401c8121079200cc2078fe10259048610f83730322004c1cf83a30072048413083c520860902130c2ff06be0906152843e82430bfc0cb840f06c6155444188851fc2201c98093810482120481f832b04d2048201cc09b053a445415780d5081e3f8401c888319f21d2415c421f8026422400983a3012a0e7c04d819d043e09fc27e8346843f0a94118826105b2096c3c1821e84c30bfc78c403380660f2212bc48308e500a6250802884a7128c014424d893e00a203ec07d0051092e2a18028849317cc014423b893a00a211ac49b005108c62f58028845f125c014422d892a00a2100c493005107fe248802883f3123c01441f5891a00a20f9c48b005107be244802883d7121c01441e1890a00a20ecc46f005107062548028837f129c01441b9894a00a20dbc709005106969c082aa826f0bcc09b419b81ca092a084c5cd0211061e36984cc820b0f7c082418381420a420b5c05f012905868cc827c829f17d4014414da59a02520a5c14b08722cea0a5c0c701922eca03dc07b005104ee29a802881df03bc0a68d90825f0bf4a10410b85f60bfc60240ad834a05ac00e4077a7d220b440c85ef072e061a037c46d005100960db80bd03520092030c1ad021e06dc0d480bd024a05bc2574025824a06b4087839107f64e4c06f93d907e206e44108819004a00a4433865b259a1f3c399878100de0c9c38680771bea37ec0eb814f00c21b0c1168189049a37ca03bc6e5035a0e441f8810f037220844338781064e159440c80250b22165c030819b031239647258ded1c9d01862f787b90f4e38f473087a103f1005e3a181ad021e052c8948821103240740d883f7082e04940b78077015a060c09d81bf051606242ee85f7002e20240854017836e19ec00b816124ca036405c812f00da01846c5927b014e11320c1c1ad021e060c40b88072252052e32185a0815b0e440d64077a74a01ec03c8077039e0a5c1a281ad07e2043c092816f015a093c32780a7088a208c41088ad10ce22fc0e08325064e0c1c0a58d5f04ca08da0a5c3f1021e1cc411a8341029634720e0c7831012096a0dfc2bb06060f920d6c125041604940d683fb00264e4c16c92ab06a6029c32781b702de14fc0df835710124074005852522ca032c17a8fd2837f4c1c97d41ad824a06dc0208347035a0ef420781bf071e082c67084be837f06dc0928041035a0ef41a38139037b14a44418fe12602082a0d6c125068e06dc0208397222a04ec1a0834d02cb0a940094163884a414c0e081650686463200fd12f003d053607980ed1c8904ae0958399072a0e0c54a412b84da297a094c30f0051040e2278028816b17f4014c029029a04ac05a81ad194a193c1ac8103212a319c0df85dd0c1a17fc54f8cab02520a940b14103825602d46548103037a319a081c12b016a0d6408184230852058c5bf8369047a32aa0dfc12b016a352c1ac41bd825602d4014814d04c20b7c0b19089195506b609580b525720d6205ac05f009a058c84483fd00520534092820105be0a94228404d868a004a014d2bf02560d6495c804d02564afc65281bd187e329c29f84e10cea02d401487db035a2dfa0dec627009b04ac1ac83f90026198c8679393009a07ca095c1bd257204aa0dec12b03b20534072801d037e0e5c0148b8b037a2d7c17b812b24e64a9c5a7872707d60a1c05482ad02f106fe215812b03b20534072801d072e06f420781e1012a4fa47f0888319f206fc9f4882f10ae04ac33a840f05ee031c0e880dd02c60efc93a886083c3092c09541d9837a04ac0ec816303c207bc84481eb054a2e2c935861683df07840ec816307da06f4095938103de201c44281f5081a0bdc217839707160074935839d16d907d60de812b16be0a9493590890c2d07860ec8163036e04ac33a84230fb649cc34881f5004507661f6840b0702078417b842f110a201c9c0812b03b206dc0de92730d2207ac0fa802301822e2a0f0c381037a04ac6259381100e22148e581be83b30e0420583ed02560bdc2178885100e4e040ec801d0c1a331467b9273181d07661f6840b07020bdc2178885100e4e04095888310da215421581e103a233145c585ff018202543a58cc303b21ce20f0c39703c106f6313812a82d30ebc6da41598e8a0c02096c8830aa904ae00981250256026c09a412b82b2053409582fd00260a9413d8450825707cc0a681ff085605a4096840502b20fa4092844b255204ac321865b22ae06f20ffc40d081e07fc91583ce809b0fec0ac8315052e092495682ec805300a4026417b8882)) (q (ReplayFast.packedGroup 6 0x4dc2031c08701d203940008241029200e401b808b1eea0194031854f00ce03ac08e82590462025208ec32d023a2cf2033c06300ca019c7588e8d1d4239b4125815c80cf019c08a806300ca06047358eab03d616a4752809503b6061a0c0c1f5049639a47458e9d02bb090c1a48bc2822b04540ae8eb303ea3aba0aec1b904023aaa08aceb11d5a07e475a4103822a040c62082ff176105260ae808701d20394000824102923dd42a7925e8293052c073832124be153c05e81491b7a05be6dc81eb1b6d052e0a582ff0671057604380e50002366c079815d0a9e3dd40b78181005208b40e08ea320b23aa20c0cea704a607cc75a90591d5905be90782c30d3e41540b78eb5045e3ab20b7c22d03823aba0aeceb1005208b40e08ea51d5612cc75941498512143c2218f7507a60e9a0a1c11f010d03a6969901d010e0904048803901ca433c06240ab83ae0b5c17d84b6810f004c967805b8026016c26283a5048200047f5815b010e0bdc2028743027205747948e7501ce36d404282490896196c1ff40878752084c0638013080a1d0c7f583a50272057473a408185120cd202dc125010202ac02d40818a5e0512000c24100021844304860f0006020404a8125022e021c13f80e905fa0bfc0e1825d04a1021e00086110c1e18240018081012a090408b8125010e0d1c1de838f069a0bfc1b482d904ba11aa043c0010c22183c3048003010202541208117010e0bfc16f825b00be41ec718841c822f0494274808705ee08ac16f83fe810f09fc16f840681030004308802b8582004a000d2d50001000e02182208003050c04380e50c0e0204001824100021c4c38781170d121a1c3b387650a9e00ac31389750fb6031435880f10396027604e81dc822f090431381168003050c0438607012a18340408003029206541018000819f3d2c1298f368003024c2e0827d000203b4073821f019e06bc7fd84e28003024c6df8db91b5a07e42d88dbb0002153c8c284608287021c303860d0102000c1d2814302930a041418d290b82024e11180928287021c00180810482189c38981170d0e03fa08bc0db24bd03fe0c0875310c10316062854f017a13fa062c33f21b2497a043c0870102000c09c80c5074a004a067ce79045e39fa062c18b1b6a073407980e71e4e39d41618f2303e6094c79284b91e55024e6db8dbf03de36e2043c08102b602ac0094083824a026a040c05d098a051414481250a450176939803080774f8c9cb40318c4e2e8a001c031000600ec02bd273174500ee3138031800605142628405084e00ea001c003006204e402b40318272169411c819d032606640b78edd1d7e016c07f8345010e02043d085c50f323c9402e808902923cb4407881320be211488f8f0704ce3bdc018874e8103020c040850b06da056c13384050e8628dc15d405b8482033a02bc19d03323afc0c98edd01fe000c092816f012a015c309856504720dbc792805b1e5609d437b8ef7022e3cc43ba82a50f45016e0f78f2322123cc408b8ef720c2405c6924057800216c48b98003033a04e47924003810602040ce81930332183430380e5012a099413486890d0e0874136802b00ae000c0718e79215e050c9f54003847203148bb814304ea3c247608ee11e4a382c77c805b01fe02e40498002818b03149c48e06818b02e49d8809d04aa000406293ff0c8103163d48f2480af00ac0f7827901c6015c7088ee701724ec42d8809d04aa000202bc0e3047245dc13a80571bfa3b6476b80bd052e14aa02bc1d90ece015c7968f0724523bda02bc0e300ae031476492291d75031607f80c480af3804779842d017a0a5c02b40c58006069c04980c5106a4d944468d5b1c0509e60f782391cce399473a8e7f22ee09d47388e6f233e23940d3426d8a9e09a210ec08104ca09a434386890c0e0254072860d0106064c2a7802b13e639dc76f80e31c1202e49d8809d0c8208749618a2884d3064c132826d23b2181c04a80e50c1a020c0408239033a066423d92b913e602e4049826903b209e47938ec31e6e03fc0f780031e9609d477d427981d6078473b426d9dc603ac73342699e8203ac73c42658482098e31380da848304242758262842301bc1088cb6822b045417b82ff176904261318109048219dc214937c84c7090433b8f46821309040488263012a19dc91581b1023e4ae42148d1302124cbc19f868904620982131c607205109866de80ed1c1d090699280128447088c79d81f31e89088e11782531e69087e705822f1c2108460818cae83bb141c27641db8ce610d20e8c00508cd06d601781b3885649cc009812514764224152835304ee025416f844c805f0ba40e88883110a3f84478880703b6189c5f3840d005e098c5a8402f85d2189c5f3816f0cea03040e281b30e96070c60a8bf3036a032c6b18c170c3e186c017824b0a65076e00e82e903a2220c7f086750caa088c3138be703b62d44689810883b7103413141d185d2077432a816d0c4e2f9c2068211085e0f9c26f833d03b603945a88bff03a20072108c38107162ffc1ce8bf283bb189c09741c780fa01ec16d4179a112004a02fc17900be2e120bcc1dd14b20e5c0e38179111220141088153172505e621f862716ca077452c839702f249cc5aa421183ba29641cb81c7087e195c3138b6505ee077452c88f9172e) (ReplayFast.packedGroup 6 0xec01c8373024a14e400a806504a2070c139805301460174115813711063f8401984290cfa48dc9be879103a611c48c780bf0f3a1e7c93282bd229a0b5202ec551004200c4092854d007e012c01d853900ca00540e1805301460c2a029c273048e094429c80690456014c07c87ff1fc20172032c125002a0dcc02080a719ce208c4038805110a03e421780c300ca019c0c74065881e10243ad922b20820c3201dc1250a720a741b58035068e09fc035864f014e019c0838289018603241d4842500760b8c3ac922703bd012e2a8854d009601941b580a704fd01962a8854d009613cc0da85510a9a00c40258299024a010401080a704e60e1c03283c90066103c8b640658aa21534018804b024a00840098299014e09cc1c381a9014648dc05f8f8d057a13dc8568f86809700fc2a8812500621534025806b00ca093c00a82b880d70b9400a836a80cb1544092854d006200fc0258155070e0542025c551024a00c4010854d0a72012c032806704fe091c13b8273045601a6146927f026d019e092806706d60d1c14a864f020d019e0928067100a03e4061918f00fd019e4118889034a0d4c09b823280cb15442a680210062049429c828900a603e43ff88011fc2201c02e81a506d60cd41e6405d84fe48ac0194057836a0daa029c2890186086a025c125008214e412782d9053a0944673864f103a041c7f080c3231e035201fc551024a00c4010854d003a044478880310aa204941dc4031806215342a8803f0042085201fc5510026020c09a403b884a4102018c55100261c54010854d0aa200c4201825d016e030401d81ed040a00fc1ad93e504f900ee2a8802104ba02dc00c80c080631c54018803b0182006401fc20513cd00ee018825d0e2a030493293c30ec60404114820500331d4c00c40318042154412e80b6804300c4010803b0e2a1dac01f87350e7e046a01fc03100761c54010855101821dac98b815b024a107c11292f91fca4f8c0b0403b8042154401d82c1028900ee01080310a9a154401d80df098900ee0928289083e41048108087003a49f400681111a1e4f8c8fd83b9039900c62a880310eb600ec86780aa807715440189317002500de18c81cf04560bc408c40318eb615443b180212112025415292a7022d00862a88012803f007c9f1825f02fd007e8ec847524bd006e0188144801b0174120800d05b60bfc1bd400d824a05140108565003e090400681110036014c12883b909b9006e09282ff00f20d1c029801b04fe4c140f880948043007c120800d00420bfc02e8145024a0dec0298111068e01e413f810f07720df2010c05d003e0514040825a803f015c262400d803e00342a88067006e018c1b284c500763cbc6da802100d601a40698f071dba091416d829f027a0aba010c03700c60d94092803b1e5e073404c8db5028a003400f854d003a02e403c802105b2096c0898ebf024e445406b403b824a00dc0a2829700c60d94006801f000a00ec01f8e07039a03b426884c7099e4f841be8f2b1e463ca49d98ef6807f0d941e880b3007e02b400e820f132618044a7403b800a100c0588431039900de03384c5028a0a240318365001a007c16281771cea039c0718db51c0e0ad426884cf271e00dc8c98f251e563ca476e91fb00961ba42d48f0704ae170c9fa400d80c600ec1b2800d00ce39d40758f26801b00ec0338063001a0f44032400d80c600ec1b28145098a0034797806701dd00361b28007000a4f8c00683af276900ee313806300da457c8c7814b00c60edc095803b1d3d01b6031806c80cb04ac0328f2680db04ac1db806c8077018c09583b700760192033c087024a0eba032d40100ca14e492f800103450196079812b1b6900ee0758063007614e49da403b87a239d200fc03b076e019c01d801f003a01ec0328db4803f019c032803b003e071c092816880db3c9c0798db4803f00c403380650a9e00ec03983af0e8a497c045806d003d022e7928f2703fe36d2039c54f00760564a1c86f50e2e0edc1064067807604aa032c03b011d018e0a1803b80ca00ec0318241202a425a032c063280600ee03282410002021c07480e500c600ec039854f00ce1d9407b808b01c6040c131811c820740dc25c82e71b5236846ce82c90205022e07b808b206e12e4173814b1b1103de07680e701ee00a40ae84b91bc903de0768da51c9612e40a440678076019c0768181021603da0c0c02903823932033c03b04c2189c06d814b00cd05760768029045a39220a4c1f31ca5042e07682531c9503de72c80ed1bb9019e6d0824d1b4d019612090150002021c07480e500c600ec0328ba300ce07a40ae4065a4e6021a01dc03b202a019201dc03101ee153c15e803b211d019699b91c100ca019c15e80f78a9e4182033cba30fee0b9c2a7806703aa008a039c0f700c600040858073023b0474073814880e701cc085800102bb27240de4149a6de047411680ed1bcd01ce08580f700c6021c07480e504820524071814b05ce008c489828900e505260008196823b4dbc04580e31b4607ac6d0410b810e139410140f784ca021a045cd931b2a07ac6cb406785fe0bec085807d180e03dc0e14063810e0394120806304be018c12093e300c6000403381a300c60904000808700ce42fc06d80e901ca438c144806907621d140cf4067806e))) (q (q (ReplayFast.packedGroup 6 0x2ae0fe8016814f047c00b40a592ea005a04dc203002d02667a380168117066c00b40238046005a044d437002d021e6998016810b344c00b4083a6c6005a040d2df002d01fe47c801680f349cc00b4077a572005a03ac503002d01ce339801680e31a1c00b406d8bfe005a035c60d002d01a6305801680cf181c00b40658ca2005a030c611002d017e33a801680b719dc00b40598a9e005a028c68d002d013634480168097195c00b40498caa005a022c691002d010e3138016807f012400b403789b604a2014c03f005200dc7c74031809636f47a181f31e7100a601f80370052372a00ac1c11f29004e2208c15014a2ca2005c0150c4e004c00a8627054a002a00ac015002e3b4c2a780e5003a00c495f81cf01b6008403d80430672366c0228c89027a399c87f909c808b008400b801501ca073c06d854f003a01ec95f80430672366c0478ed30cea03fc8448cfd0e26088430b8e7f027e354c3dd8e6727ba39d2021c021002e153c00a80e5003a01ec0219089044204fc03b4043802a005c769854f01ca007495f80210086066c30b404381ca073c6a9924d0442059c09f8170806300540e7801701b600840648031040604b41104031802e066c00a4019816a4f7a00ad2d5039e005c06d80210032080c04a819125aa006404a866f002e008410181cf01b6153c29c8031081e010c5948c5107da031c17b80dd0ade33c41b980a500ea01f460a8bd5002a0132021c539002e153c96a8019012a00c433a804315ea029c9c0881d1fc23fd461d886124e6008a021c40f0cde14e406382f7008a15ba018c1cf0085006696a81cf002e153c29c9089003200c4021cc43067232bc58b864f08ae49cc60340318062010c57a8c3b27020e044038885239649cc5f44043818e0bdc3578b0d00860116939844080870bdc063840f035615bc07c86250fde0d7493981c2806332545948c5107da031c17b81e3050e06cc60a4019802e42242a785390ce2032400c840f26023f84441803100860bdc2b7804516160e040be81b4808b02940da404398720e048e581b48063006400b8675019214e42708ce30f361e54980882f0fda19c49d4874b0fb60f4c32a80448033005c84492d50a9e00646208aef186a104c11e80bb18510066064867125aa005c2a78539082a0064939805b031a15ba00cc0170cea14e40d083d50e961e6c3ed83d30caa05b402c401782ca002a00ac18b004241841618e5f050500361fb82710121002e00680131476002a006c0150026005c21182cb02f20034092816d020a0bbc3ad80db00fe006401887730e821cf404480cd06221f6431a80510efe41b410391a30c2a5014967808500d500c623c8613022900663b092a700170b0400540158026005495581530015005e00981790856002c04a804302690036009800d038a002a006c319003248ac95583fb002600348459089002e00c202ec22d040207ac6d98f1b1a5a3c4a02dc12f015d015e0208f3680a702d4158404d9b3e3a440f98e92809705bc014822d1e6900fe01f8f92808336ec0f98f40807736dc0ff8f34805f00bc602402b88d2165434f802b001e415201acdb7046a36fa019c23b1e7500ae350845f09d900960678dba803f3c9479181ef1e55002e005801f002a1d6c177401f803e002e00593250016016c05b401f8eb6057c15284e705de0d9c16592e919ca05d401d85cf0da201c430981bc801704940058019211248ac04a801f06f60ea40128346803f007c0d6810f05be089c152805e804b17bc09f84b1102a3f849cf8034801704e40928025054a002c0999237222a4f7475f4025824a0064015837b004a0d1a015c1250032007c0258019024a007c012c10f054a04cc03f93c4803f00741a8865f054a112c210850d097900660158125008209fc00c83c9081e007c11582f7027200cc217401f824a014c29781c2803319f4015804d08e2463c0928053038609fc430922b0392006411587490d660bdc00a8025218a1b7c0f6801e8067220c7f0803280a7014c092827280a7014c115804d08e2091c84483e1005609fc06580570792030409c84c280af0fac09c80dc80a7091c015827f24560f241c580f4809706b41394031a19e0ccc01884f9095500c61cd8351097a0bc4018832f014a02441d082db06c2012c210403187360d4425e801d0cc20fe432c812300620b6a025c351097a007411c81f70a3a085a01fcdcd03e63e4201bc22d03d63722012c2470a7e09da00ac0210aa5003610a800d003a02f40d48015006e004c0128060802b01fc9cc400d810e433c05e81a9001a154c71c88fd04961202006c021001a021419f400d805600340438021002a3c5a00fcefb04e6091c128922b045604dc06588831112215440280fb047e413c1684015824a00fc00f80150a7e00d4123823706124e0429788070432221409b401f80260dac13b80570a1a0a94226400d8056007409281110042007c0068e34807f082c29f8352806307dc77a4021807e15448678125006200842a68157042900fe0188551024a153401d809b003a04440108e34807700c4010854d0aa20494020803f00960dcc01d805300ba019c217840f00c9019e2a8854d004200c401f804b00a60174240803b11063f849808065a4560f0a02ec277049e00ec29c806709e606d2029c5510a9a0084018803f0096) (ReplayFast.packedGroup 5 0x2c5d6400780b201e400584b4800b0e5c19c4003881643da000c0a70002003c00480150ece0124007801500b2000c8bf800720ea021400280d7241e34b4118936e800700240078015264201640128029002e00bc00780150ece002400180590036004c0f3803900220b1c15e81cb0e2e023424c4029805e018c019401780120054990801701d200a2017d2d3047208c4004800f002a4c843b2876700060164009827504de01e405e802f088213c471d8e5b1cba38b438c806f11f5004e1188009001e0054990800300b200a403c80bd01ee37640098d9680670024007801526420164012cf1500ba3c6200ac0090136005200bc09f012100560de800f002a016400b89f2802b00940848014804b0024012809501d20052012c037001e08c4012806f1bb23f0402180db0f5e3ab47e280e10dba0b0c729402584620094007803325a6010c0058b6317060bdc00a403380162d02012c07d036e377200fcb9101962d82008c6fb058e1c5a007c0010089002603380730131000600f806100d6019c0008083019e11ec9908011004a1aa4007804700e2013402c924480030004030806b001201dc027400180660004789403380c2007c0338093006a1d940608032806b00ec02b40338086036c02f803b012601040268765014a4ca443086f70d624614078809d272d007e033806100d606740488095010201c4026805901860a3c01987db07a61f4402c80910ece007c3dd8f3b1e8a032410840338102019c001800b09d601e4011c059096a008a012c06100ce033c9908025006600d2023cd491a7e07bc1298d43051e33a201fc05f00d601a40478065008e01ec01f807f25d2002c3b280c120fe2cfc6d9403f80d601a4047803f00da02b4049404780d601dc00e4033804a06fc019401380de004a01fc03f00e215f42c680651a4202ec3e7933907b2001c97b8640807f01b40358069007d00ee01d81e1047636e2004c05900ce01ac0d78008805b01340388641019a00b43518460805707ec039802b0162001c002905514061a7c2308583008d00ae01587e6819f019c035808308f61a7c0e8401188f611e400886aa8187132c4f940bf81864ce2024c0490299005600a80be819b01940388960819310b478d4015819208b400a40c99b9608046e7400988c2118c35186a10012158c038804d000e001427693550c81031e31e857f121903162ae86168187001c97b40bf9f3237341178f92805f0a8c15e802e813f0eb401c405580aa027c1f14017a512005a05dd197002d00f601e80168173031400b40b78242005a059c16b002d02c60a38016808f011c00b40af830a005a056c1e5002d)) (q (ReplayFast.packedGroup 4 0x480483992d701b206ec93280a122fe00c4001841b0112016c0d88021000201342df861711164c5c01f40078006106c21b83d7229201642248087011202440d880210002001c02685c70012024c04781bb262e09ac01381830b7d00260018087011206c402c8021005a02fc18e876a800f02f402d81b1003a014405b862f00ca02bc004800702f6053c1308dcc801306ec01e81630379001e6cc8d97040209346ca802b1b2500162b080c48007010c001800b000a01e45d64005a57e001a001c007257e00840008059003a002c0028339000601ec003853901f61ffc40188f1103200345ba80190282022c05940058006002c010800100b2007403d80070a72002400f80cb000a014c007807901562d1c2048cf8801f012c4448887100a206407e8189014602a40869195168d003602f802121122184059874b0275002602c80210002007403d853901f6001c4018819016a0e5c73181888007002c5b18b83081a000402c801d1722008403d80070a72000c03c800916a5000e07d88051112000c03c8b52800700041f58003026a2dea004c0a901fa2014002888919f1001e003800b00b200840008009011e10cc006802300e9002600390cf0171001e010800100b2007403d800700f202f400584b51b19001e0008059004210cc00380791c0a) (q (ReplayFast.packedGroup 3 0x400580050ed6004483b809701a20b842df80c7041100460108007001200343b5923500020134001805b0362190402c81bb24ca00442be80928023118c049400f8002008400580050006016c02c801d011e0042006c00100420134001805b03621904005800500b200743b28767001e0034008c03f0c2e42cc9829077076e49940988172801b0004005805b0e1e1c4c006843d0e4a0a4c19b400b8abe002a006c05b03620004006400f80b606c4000808f03761c3c389800da0ee01542df800b8ab6185a004c0090142286c0014009a31e000a003c003083610dc1eb805b1a72016404380890122000401080070eca) (ReplayFast.packedGroup 1 0x810042000402c801d00f6000c0e280050006016c04c40058006463c00287630182000a002c007009a000c02d802103620024320800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29045 : (runProg 6 (evenMask 217) (s29045,get4 s29045 0) p29045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h88 h103 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3393,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z4527,Z920,Z920⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5449,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2270,(R (R Z6932 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨Z175,Z3613,Z175,Z175⟩,⟨(R Z1040 u88 88),(R Z4971 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1817 u103 103),Z5633,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u64 Z2447 64),(R (R Z7077 u16 16) u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z429,Z3858,Z429,Z429⟩,⟨(R Z1223 u56 56),(R Z5119 u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1949,(R (R Z6042 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2614 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z585,Z4231,Z585,Z585⟩,⟨(R u60 Z1420 60),Z5259,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2166,Z6579,Z2166,Z2166⟩,⟨Z2946,Z7605,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z959,Z4595,Z959,Z959⟩,⟨(R u93 Z1591 93),Z5488,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2300 45),Z6954,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨Z1833,Z5687,Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z7121,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,⟨Z1328,(R Z5149 u103 103),Z1328,Z1328⟩,⟨Z1983,Z6146,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4326,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1444,Z5298,Z1444,Z1444⟩,⟨Z2187,Z6738,Z2187,Z2187⟩,⟨Z3045,Z7690,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z4908,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6979 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z299 u72 72),Z3715,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1146,Z5063,Z1146,Z1146⟩,⟨Z1854,Z5738,Z1854,Z1854⟩,⟨(R u49 Z2525 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,⟨Z1357,(R Z5200 u103 103),Z1357,Z1357⟩,⟨Z2035,(R (R Z6311 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z7453 u16 16) u80 80),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z696,Z4370,Z696,Z696⟩,⟨(R u29 Z1471 29),Z5353,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2220,(R (R Z6790 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u60 Z3076 60),Z7776,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z4941,Z1009,Z1009⟩,⟨Z1759,Z5588,Z1759,Z1759⟩,⟨(R u109 Z2364 109),Z7025,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3761,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1193,Z5093,Z1193,Z1193⟩,⟨(R u45 Z1873 45),(R Z5907 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z557,Z4190,Z557,Z557⟩,⟨Z1396,Z5226,Z1396,Z1396⟩,⟨(R u109 Z2122 109),(R Z6402 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2867 120),Z7494,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4439 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),Z5418,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2244,Z6887,Z2244,Z2244⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4534,Z925,Z925⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨Z2277,(R (R Z6936 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨(R Z189 u72 72),Z3617,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u93 Z1070 93),Z4979,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R Z5655 u103 103),Z1821,Z1821⟩,⟨Z2472,(R Z7095 u88 88),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5128,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z6081,Z1960,Z1960⟩,⟨(R u60 Z2648 60),(R (R Z7414 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4256,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1425,Z5263,Z1425,Z1425⟩,⟨Z2174,Z6713,Z2174,Z2174⟩,⟨(R u126 Z2989 126),(R Z7634 u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z4604,Z970,Z970⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5510,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2307 45),Z6961,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3672,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1117,Z5007,Z1117,Z1117⟩,⟨Z1838,Z5710,Z1838,Z1838⟩,⟨(R u113 Z2511 113),Z7131,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,⟨Z1335,(R Z5157 u103 103),Z1335,Z1335⟩,⟨Z1994,(R Z6186 u88 88),Z1994,Z1994⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7437 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4330,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,Z5321,Z1451,Z1451⟩,⟨Z2198,Z6744,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7701,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,Z4915,Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5537,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),Z6992,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3721,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1155,Z5067,Z1155,Z1155⟩,⟨Z1858,(R Z5762 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z536,Z4148,Z536,Z536⟩,⟨Z1368,Z5209,Z1368,Z1368⟩,⟨(R u8 Z2043 8),(R (R Z6326 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u126 Z2780 126),(R (R Z7459 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4380,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),Z5366,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2225,(R Z6819 u88 88),Z2225,Z2225⟩,⟨(R u126 Z3202 126),Z7798,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z4953,Z1019,Z1019⟩,⟨Z1763,Z5599,Z1763,Z1763⟩,⟨(R u45 Z2384 45),Z7059,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3794,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1198 u88 88),Z5097,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5970 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z562,Z4199,Z562,Z562⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2145,(R Z6458 u88 88),Z2145,Z2145⟩,⟨(R (R u120 Z2887 120) u128 128),Z7513,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4471,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5423 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2249,Z6894,Z2249,Z2249⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4558 u103 103),Z931,Z931⟩,⟨(R u29 Z1564 29),(R Z5465 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2286,(R (R Z6940 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R Z193 u72 72),Z3632,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1083 93),Z4985,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7108 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,⟨(R u93 Z1293 93),Z5133,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,(R (R Z6110 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u120 Z2666 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z599,Z4270,Z599,Z599⟩,⟨(R u60 Z1429 60),(R Z5277 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2178,Z6720,Z2178,Z2178⟩,⟨Z2999,(R Z7645 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,(R Z4632 u103 103),Z984,Z984⟩,⟨(R (R Z1653 u80 80) u88 88),Z5515,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2315 109),Z6969,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z290,Z3680,Z290,Z290⟩,⟨Z1128,(R Z5031 u103 103),Z1128,Z1128⟩,⟨Z1846,Z5718,Z1846,Z1846⟩,⟨(R u113 Z2515 113),Z7145,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z507,Z4123,Z507,Z507⟩,⟨Z1347,(R Z5166 u103 103),Z1347,Z1347⟩,⟨Z1999,Z6238,Z1999,Z1999⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7441 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4338 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),Z5331,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2209,(R (R Z6780 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7734,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z4925,Z1001,Z1001⟩,⟨Z1729,(R Z5551 u103 103),Z1729,Z1729⟩,⟨(R u109 Z2356 109),Z6998,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1171,Z5079,Z1171,Z1171⟩,⟨Z1863,(R Z5790 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z7224,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z544,Z4155,Z544,Z544⟩,⟨Z1382,Z5213,Z1382,Z1382⟩,⟨(R u120 Z2073 120),(R (R Z6343 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2810 u56 56),(R (R Z7472 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4392 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),Z5376,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,Z6831,Z2235,Z2235⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,(R Z4958 u103 103),Z1029,Z1029⟩,⟨Z1788,Z5603,Z1788,Z1788⟩,⟨(R u45 Z2397 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3813,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),Z5105,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨(R u49 Z2589 49),Z7379,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z567,Z4208,Z567,Z567⟩,⟨Z1412,(R Z5239 u103 103),Z1412,Z1412⟩,⟨Z2157,(R Z6478 u88 88),Z2157,Z2157⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7532,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2254 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z4571,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5475,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2294 u124 124),Z6946,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z4993,Z1096,Z1096⟩,⟨Z1829,Z5674,Z1829,Z1829⟩,⟨(R u49 Z2494 49),(R Z7112 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,⟨Z1316,Z5141,Z1316,Z1316⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z606,Z4296,Z606,Z606⟩,⟨(R u60 Z1433 60),(R Z5286 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2183,Z6725,Z2183,Z2183⟩,⟨Z3041,(R Z7667 u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z4675,Z989,Z989⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5523,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2321 109),(R Z6974 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3688,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1142 u88 88),Z5058,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,(R Z5726 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2519 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z511,Z4131,Z511,Z511⟩,⟨Z1353,Z5193,Z1353,Z1353⟩,⟨Z2030,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2030,Z2030⟩,⟨(R u126 Z2769 126),(R (R Z7446 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4347,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1465 u124 124),Z5335,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2213,(R (R Z6784 u16 16) u80 80),Z2213,Z2213⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7748,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1005,Z4930,Z1005,Z1005⟩,⟨Z1749,(R Z5561 u103 103),Z1749,Z1749⟩,⟨(R u109 Z2360 109),Z7016,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3756,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1187,Z5089,Z1187,Z1187⟩,⟨Z1867,(R Z5818 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z551,Z4166,Z551,Z551⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨(R u109 Z2110 109),Z6366,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2820 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z750,Z4404,Z750,Z750⟩,⟨(R u93 Z1487 93),(R Z5391 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2239,Z6849,Z2239,Z2239⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3591,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1036 u88 88),Z4966,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1812 u103 103),Z5619,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7073 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3823,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1212,Z5110,Z1212,Z1212⟩,⟨Z1945,Z6006,Z1945,Z1945⟩,⟨(R u113 Z2604 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z574,(R Z4222 u103 103),Z574,Z574⟩,⟨Z1416,Z5249,Z1416,Z1416⟩,⟨Z2161,Z6538,Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z7571 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z905,Z4519,Z905,Z905⟩,⟨(R u93 Z1529 93),Z5438,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2259 60),Z6910,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,Z4528,Z921,Z921⟩,⟨(R u93 Z1534 93),Z5454,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2272,(R (R Z6933 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z181,Z3614,Z181,Z181⟩,⟨(R Z1041 u88 88),Z4972,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u64 Z2452 64),(R (R Z7078 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5121,Z1254,Z1254⟩,⟨Z1950,(R (R Z6043 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u113 Z2615 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4235,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1422 60),(R Z5260 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2170,Z6586,Z2170,Z2170⟩,⟨(R u60 Z2962 60),Z7613,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z35,Z35⟩,⟨Z960,Z4599,Z960,Z960⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5489,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2302 45),Z6956,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,Z3653,Z247,Z247⟩,⟨Z1111,(R Z5004 u103 103),Z1111,Z1111⟩,⟨Z1834,Z5688,Z1834,Z1834⟩,⟨(R u113 Z2508 113),Z7128,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z498,Z4083,Z498,Z498⟩,⟨Z1329,Z5150,Z1329,Z1329⟩,⟨Z1984,Z6154,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4327,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,Z5313,Z1445,Z1445⟩,⟨Z2188,Z6739,Z2188,Z2188⟩,⟨(R Z3049 u124 124),Z7691,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,Z4911,Z994,Z994⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,Z6982,Z2329,Z2329⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R Z1147 u88 88),Z5064,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1855,(R Z5753 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2526 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,⟨Z1359,Z5202,Z1359,Z1359⟩,⟨(R u8 Z2037 8),(R (R Z6314 u16 16) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7454 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z714,Z4375,Z714,Z714⟩,⟨(R u29 Z1472 29),(R Z5355 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2222,(R (R Z6791 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7777,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1015,Z4942,Z1015,Z1015⟩,⟨Z1760,(R Z5590 u103 103),Z1760,Z1760⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7028,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u8 Z356 8),Z3763,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1195 u88 88),(R Z5094 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1885 45),Z5958,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2574,(R (R Z7299 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z559,Z4192,Z559,Z559⟩,⟨Z1402,(R Z5227 u103 103),Z1402,Z1402⟩,⟨Z2133,Z6414,Z2133,Z2133⟩,⟨(R u120 Z2869 120),(R Z7501 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4443,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2245 60),(R Z6889 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4535,Z926,Z926⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2279,(R (R Z6937 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R Z190 u72 72),Z3618,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1076 93),Z4980,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨(R Z2482 u128 128),Z7098,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨(R u93 Z1286 93),Z5129,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z6090,Z1961,Z1961⟩,⟨(R Z2651 u56 56),(R (R Z7415 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z593,Z4258,Z593,Z593⟩,⟨(R u60 Z1426 60),Z5268,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2175,Z6714,Z2175,Z2175⟩,⟨(R u126 Z2990 126),(R Z7635 u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R Z4623 u103 103),Z979,Z979⟩,⟨Z1606,Z5512,Z1606,Z1606⟩,⟨(R u45 Z2312 45),Z6962,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z267,Z3674,Z267,Z267⟩,⟨Z1118,Z5023,Z1118,Z1118⟩,⟨Z1839,Z5711,Z1839,Z1839⟩,⟨(R u113 Z2512 113),Z7137,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨Z1995,(R Z6187 u88 88),Z1995,Z1995⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7438 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4331,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,Z5322,Z1453,Z1453⟩,⟨Z2199,(R (R Z6749 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3060 60),Z7705,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z88,Z88⟩,⟨Z998,Z4916,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5542,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),Z6994,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3722,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1158,Z5068,Z1158,Z1158⟩,⟨Z1859,(R Z5763 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z538,Z4150,Z538,Z538⟩,⟨Z1374,Z5210,Z1374,Z1374⟩,⟨(R u8 Z2045 8),(R (R Z6330 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2787,(R (R Z7462 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z721 u80 80),Z4383,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5367,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,(R Z6820 u88 88),Z2229,Z2229⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7799,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨Z1765,(R Z5600 u103 103),Z1765,Z1765⟩,⟨(R u45 Z2386 45),Z7060,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3799,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1917 109),Z5974,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z563,Z4200,Z563,Z563⟩,⟨Z1409,Z5236,Z1409,Z1409⟩,⟨Z2150,(R Z6462 u88 88),Z2150,Z2150⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7515,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4472,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5424,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2250 60),Z6895,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R Z4559 u103 103),Z932,Z932⟩,⟨(R u29 Z1565 29),Z5468,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2289 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z194,Z3633,Z194,Z194⟩,⟨(R u93 Z1088 93),Z4986,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,Z5667,Z1826,Z1826⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7109 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z475,Z4058,Z475,Z475⟩,⟨Z1304,Z5138,Z1304,Z1304⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u120 Z2667 120),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z600,Z4272,Z600,Z600⟩,⟨Z1430,Z5278,Z1430,Z1430⟩,⟨Z2179,Z6721,Z2179,Z2179⟩,⟨(R u60 Z3009 60),(R Z7653 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z4651,Z985,Z985⟩,⟨(R (R Z1654 u88 88) u128 128),Z5516,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2317 109),(R Z6971 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z292,Z3682,Z292,Z292⟩,⟨Z1138,Z5036,Z1138,Z1138⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z7146,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z508,Z4126,Z508,Z508⟩,⟨Z1348,(R Z5167 u103 103),Z1348,Z1348⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7442 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4339 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5332 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2210,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2210,Z2210⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7735,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,Z4926,Z1002,Z1002⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨(R u109 Z2357 109),Z7002,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z343,Z3737,Z343,Z343⟩,⟨Z1172,Z5082,Z1172,Z1172⟩,⟨Z1864,(R Z5791 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z7235 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z545,Z4156,Z545,Z545⟩,⟨Z1383,(R Z5214 u103 103),Z1383,Z1383⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6354 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7475 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4395,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),Z5377,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2236,Z6839,Z2236,Z2236⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z4959,Z1030,Z1030⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u109 Z2409 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3816,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1206,Z5106,Z1206,Z1206⟩,⟨Z1936,Z5994,Z1936,Z1936⟩,⟨(R u49 Z2591 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z568,Z4211,Z568,Z568⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨Z2158,Z6501,Z2158,Z2158⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7547,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2256 60),Z6904,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z4572,Z941,Z941⟩,⟨(R u93 Z1582 93),Z5476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2297 45),(R Z6947 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z4994 u103 103),Z1101,Z1101⟩,⟨Z1830,Z5675,Z1830,Z1830⟩,⟨(R u49 Z2495 49),(R Z7113 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,⟨Z1321,Z5142,Z1321,Z1321⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z607,Z4314,Z607,Z607⟩,⟨Z1440,(R Z5287 u103 103),Z1440,Z1440⟩,⟨Z2184,(R (R Z6733 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u127 Z3042 127),(R Z7668 u88 88),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z4676,Z990,Z990⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5524 u103 103),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2322 109),(R Z6975 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3707,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1143 u88 88),Z5059,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1851,(R Z5727 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2521 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,⟨Z1354,Z5194,Z1354,Z1354⟩,⟨Z2031,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2031,Z2031⟩,⟨Z2770,(R (R Z7447 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z693 u16 16),Z4350,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),Z5342,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,(R (R Z6785 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7749,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3543,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1006,Z4931,Z1006,Z1006⟩,⟨Z1752,Z5567,Z1752,Z1752⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7017,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3758,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨Z1868,(R Z5823 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2555 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,⟨Z1391,Z5222,Z1391,Z1391⟩,⟨(R u109 Z2115 109),Z6374,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7486 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z767,Z4426,Z767,Z767⟩,⟨(R u93 Z1489 93),(R Z5392 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2240,Z6850,Z2240,Z2240⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3593,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1037 u88 88),Z4967,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1813 u103 103),Z5620,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2421 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3825,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u8 Z1213 8),Z5116,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R u113 Z2605 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z579,(R Z4223 u103 103),Z579,Z579⟩,⟨(R u60 Z1417 60),(R Z5250 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2162,Z6542,Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z7579,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,Z4520,Z906,Z906⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5443,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u60 Z2261 60),Z6911,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z4531,Z922,Z922⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5455,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2273,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2273,Z2273⟩⟩,⟨⟨Z187,Z3615,Z187,Z187⟩,⟨Z1042,Z4973,Z1042,Z1042⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R Z2457 u16 16),(R (R Z7080 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z5122,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,(R Z6054 u88 88),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4236,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1423 60),Z5261,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2171,Z6606,Z2171,Z2171⟩,⟨(R u126 Z2978 126),Z7614,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,Z4602,Z967,Z967⟩,⟨(R u93 Z1593 93),Z5494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2304 45),(R Z6959 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3654,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨Z1835,Z5708,Z1835,Z1835⟩,⟨(R u113 Z2509 113),Z7129,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,⟨Z1330,Z5151,Z1330,Z1330⟩,⟨Z1989,Z6178,Z1989,Z1989⟩,⟨(R Z2731 u125 125),(R (R Z7435 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z617 u80 80),Z4328,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7699,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,Z4912,Z995,Z995⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5535,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),Z6984,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z303 8),Z3718,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1148,(R Z5065 u103 103),Z1148,Z1148⟩,⟨Z1856,Z5754,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨(R u8 Z2039 8),(R (R Z6315 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 Z2776 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4378,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),Z5357,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7779,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z4947,Z1017,Z1017⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨Z2382,(R (R Z7038 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z357 8),Z3765,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1196 u88 88),Z5095,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1886 45),Z5962,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2575,(R (R Z7300 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z560,Z4194,Z560,Z560⟩,⟨Z1406,Z5228,Z1406,Z1406⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,⟨(R u120 Z2872 120),(R Z7505 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4451,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5421,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2246,Z6891,Z2246,Z2246⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4536,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2281,(R (R Z6938 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z191,Z3619,Z191,Z191⟩,⟨(R u93 Z1077 93),Z4982,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,Z5658,Z1823,Z1823⟩,⟨(R (R Z2484 u80 80) u128 128),Z7100,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R u93 Z1287 93),(R Z5130 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z6102,Z1962,Z1962⟩,⟨(R u120 Z2660 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z594,Z4260,Z594,Z594⟩,⟨Z1427,(R Z5269 u103 103),Z1427,Z1427⟩,⟨Z2176,(R (R Z6716 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u126 Z2991 126),(R Z7638 u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z4627 u103 103),Z980,Z980⟩,⟨(R u64 Z1624 64),(R Z5513 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2313 109),Z6964,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z281,Z3675,Z281,Z281⟩,⟨Z1119,Z5024,Z1119,Z1119⟩,⟨Z1840,Z5712,Z1840,Z1840⟩,⟨(R u113 Z2513 113),Z7138,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,⟨Z1343,Z5159,Z1343,Z1343⟩,⟨Z1996,Z6194,Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R (R Z7439 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4334,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1456,Z5329,Z1456,Z1456⟩,⟨Z2204,(R (R Z6764 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u60 Z3062 60),Z7713,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1712,(R Z5543 u103 103),Z1712,Z1712⟩,⟨(R u45 Z2336 45),Z6995,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z316,Z3724,Z316,Z316⟩,⟨Z1167,Z5073,Z1167,Z1167⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨(R u49 Z2532 49),(R Z7203 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z539,Z4151,Z539,Z539⟩,⟨Z1377,Z5211,Z1377,Z1377⟩,⟨(R u120 Z2068 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7466 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z722,Z4387,Z722,Z722⟩,⟨(R u29 Z1478 29),Z5368,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2231,(R Z6822 u88 88),Z2231,Z2231⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7823,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z4955,Z1024,Z1024⟩,⟨Z1770,Z5601,Z1770,Z1770⟩,⟨(R u45 Z2393 45),Z7061,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z365 8),Z3800,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1202,Z5103,Z1202,Z1202⟩,⟨(R Z1920 u103 103),Z5978,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z7343,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨Z1410,Z5237,Z1410,Z1410⟩,⟨Z2151,(R Z6466 u88 88),Z2151,Z2151⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7522,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4483 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5425,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2251,Z6896,Z2251,Z2251⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R Z4560 u103 103),Z933,Z933⟩,⟨(R u29 Z1567 29),(R Z5473 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2291 u124 124),(R (R Z6943 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z4991,Z1091,Z1091⟩,⟨Z1827,(R Z5672 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2490 49),(R Z7110 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z478,Z4062,Z478,Z478⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨Z1970,Z6118,Z1970,Z1970⟩,⟨(R u120 Z2673 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z601,(R Z4284 u103 103),Z601,Z601⟩,⟨(R u60 Z1431 60),Z5280,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2180,Z6722,Z2180,Z2180⟩,⟨(R u127 Z3037 127),(R Z7654 u88 88),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z4655,Z986,Z986⟩,⟨(R (R Z1655 u80 80) u128 128),Z5521,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2318 109),(R Z6972 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z293,Z3683,Z293,Z293⟩,⟨Z1139,Z5037,Z1139,Z1139⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z7152,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z509,Z4128,Z509,Z509⟩,⟨Z1349,Z5173,Z1349,Z1349⟩,⟨Z2002,(R (R Z6294 u16 16) u80 80),Z2002,Z2002⟩,⟨(R u120 Z2764 120),(R (R Z7444 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4343,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),Z5333,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2211,(R (R Z6782 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u60 Z3066 60),Z7738,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨Z1736,(R Z5559 u103 103),Z1736,Z1736⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7004,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z347 u72 72),Z3738,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1173,Z5083,Z1173,Z1173⟩,⟨Z1865,Z5797,Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z7259,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z546,(R Z4159 u103 103),Z546,Z546⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨(R u45 Z2084 45),Z6358,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2817 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4402,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5382 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2237,Z6841,Z2237,Z2237⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z1031,Z4960,Z1031,Z1031⟩,⟨Z1799,(R Z5617 u103 103),Z1799,Z1799⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7071 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3818,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u8 Z1207 8),(R Z5107 u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z569,Z4212,Z569,Z569⟩,⟨Z1414,Z5247,Z1414,Z1414⟩,⟨Z2159,Z6503,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z7548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4515,Z883,Z883⟩,⟨(R u93 Z1527 93),(R Z5435 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2257,(R Z6905 u88 88),Z2257,Z2257⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,(R Z4591 u103 103),Z957,Z957⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5482 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2298 45),Z6949,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,Z4997,Z1106,Z1106⟩,⟨Z1831,(R Z5681 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2505 49),Z7119,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z492,Z4078,Z492,Z492⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,Z4316,Z611,Z611⟩,⟨Z1441,Z5292,Z1441,Z1441⟩,⟨Z2185,Z6735,Z2185,Z2185⟩,⟨(R u127 Z3043 127),(R Z7669 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,Z4904,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),(R Z6976 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3708,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,Z5732,Z1852,Z1852⟩,⟨(R u49 Z2523 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z518,Z4134,Z518,Z518⟩,⟨Z1355,Z5196,Z1355,Z1355⟩,⟨Z2032,(R (R Z6306 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7450 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4351,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),Z5347,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2217,(R (R Z6786 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7750,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1007,Z4932,Z1007,Z1007⟩,⟨Z1753,Z5572,Z1753,Z1753⟩,⟨(R u109 Z2362 109),Z7018,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3759,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1191,Z5091,Z1191,Z1191⟩,⟨Z1869,Z5838,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z555,Z4171,Z555,Z555⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z6378,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2828 127),(R Z7489 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z768,Z4427,Z768,Z768⟩,⟨(R u93 Z1490 93),Z5398,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3594,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1038 u88 88),Z4968,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1814 u103 103),(R Z5626 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7075 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3830,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1215 8),Z5117,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1947,Z6018,Z1947,Z1947⟩,⟨(R u113 Z2612 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z580,(R Z4224 u103 103),Z580,Z580⟩,⟨Z1418,Z5253,Z1418,Z1418⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,⟨(R u113 Z2934 113),Z7581,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,(R Z4523 u103 103),Z907,Z907⟩,⟨(R u93 Z1531 93),Z5444,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2262 60),(R (R Z6917 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z923,Z4532,Z923,Z923⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5456 u103 103),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2275,(R (R Z6935 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R Z188 u72 72),Z3616,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u29 Z1044 29),Z4974,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5654,Z1820,Z1820⟩,⟨Z2466,(R Z7083 u88 88),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z5127,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4254,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1424,Z5262,Z1424,Z1424⟩,⟨Z2173,Z6614,Z2173,Z2173⟩,⟨(R u126 Z2979 126),(R Z7633 u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z4603,Z969,Z969⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5509,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2306 45),Z6960,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3671,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1116,Z5006,Z1116,Z1116⟩,⟨Z1837,(R Z5709 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2510 113),Z7130,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z501,(R Z4091 u103 103),Z501,Z501⟩,⟨Z1333,Z5152,Z1333,Z1333⟩,⟨Z1990,Z6179,Z1990,Z1990⟩,⟨Z2734,(R (R Z7436 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z618,Z4329,Z618,Z618⟩,⟨Z1450,Z5318,Z1450,Z1450⟩,⟨Z2197,Z6742,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7700,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,(R Z4913 u103 103),Z996,Z996⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),Z6990,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3719,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1154,Z5066,Z1154,Z1154⟩,⟨Z1857,Z5756,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z534,Z4147,Z534,Z534⟩,⟨Z1362,Z5208,Z1362,Z1362⟩,⟨Z2041,(R (R Z6318 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u126 Z2777 126),(R (R Z7458 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4379,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),Z5358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,(R Z6818 u88 88),Z2224,Z2224⟩,⟨(R u126 Z3201 126),Z7797,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z4952,Z1018,Z1018⟩,⟨Z1762,Z5598,Z1762,Z1762⟩,⟨(R u45 Z2383 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3793,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1197 u88 88),Z5096,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z1905 109),Z5966,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z561,Z4198,Z561,Z561⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨Z2144,(R Z6454 u88 88),Z2144,Z2144⟩,⟨(R u120 Z2878 120),Z7512,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z776,Z4452,Z776,Z776⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u60 Z2248 60),Z6892,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,Z4555,Z930,Z930⟩,⟨(R u29 Z1556 29),Z5464,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2283,(R (R Z6939 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R Z192 u72 72),Z3620,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u93 Z1082 93),(R Z4983 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5663,Z1824,Z1824⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7107 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z471,Z4051,Z471,Z471⟩,⟨(R u93 Z1292 93),Z5132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z6106,Z1963,Z1963⟩,⟨(R u120 Z2661 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z595,Z4262,Z595,Z595⟩,⟨(R u60 Z1428 60),Z5272,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2177,(R Z6719 u88 88),Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R Z7643 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z4631 u103 103),Z983,Z983⟩,⟨(R Z1627 u16 16),Z5514,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2314 109),Z6966,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z282,Z3677,Z282,Z282⟩,⟨Z1121,(R Z5030 u103 103),Z1121,Z1121⟩,⟨Z1845,(R Z5717 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2514 113),Z7139,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,⟨Z1344,Z5160,Z1344,Z1344⟩,⟨Z1998,Z6202,Z1998,Z1998⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7440 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4336,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1460,Z5330,Z1460,Z1460⟩,⟨Z2207,(R (R Z6779 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7714,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3530,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1000,Z4923,Z1000,Z1000⟩,⟨Z1723,Z5546,Z1723,Z1723⟩,⟨(R u45 Z2338 45),Z6996,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z320,Z3733,Z320,Z320⟩,⟨Z1169,Z5074,Z1169,Z1169⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z7212,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨(R u120 Z2070 120),(R (R Z6342 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7468 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z724,(R Z4390 u103 103),Z724,Z724⟩,⟨(R u29 Z1479 29),Z5375,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2232,(R Z6823 u88 88),Z2232,Z2232⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z4957,Z1025,Z1025⟩,⟨Z1774,Z5602,Z1774,Z1774⟩,⟨(R u45 Z2395 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3811,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1203,Z5104,Z1203,Z1203⟩,⟨Z1924,(R Z5982 u88 88),Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z7370,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z565,Z4207,Z565,Z565⟩,⟨Z1411,Z5238,Z1411,Z1411⟩,⟨Z2156,(R Z6470 u88 88),Z2156,Z2156⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7524,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4491,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2252 60),Z6898,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4563,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2292 u124 124),(R (R Z6944 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z218,Z3641,Z218,Z218⟩,⟨Z1095,Z4992,Z1095,Z1095⟩,⟨Z1828,Z5673,Z1828,Z1828⟩,⟨(R u49 Z2491 49),(R Z7111 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z483,Z4067,Z483,Z483⟩,⟨Z1315,(R Z5140 u103 103),Z1315,Z1315⟩,⟨Z1971,(R Z6122 u88 88),Z1971,Z1971⟩,⟨(R Z2678 u124 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z605,Z4294,Z605,Z605⟩,⟨(R u60 Z1432 60),(R Z5285 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2182,Z6724,Z2182,Z2182⟩,⟨(R u127 Z3038 127),(R Z7660 u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,Z4656,Z988,Z988⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5522,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2319 109),(R Z6973 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3684,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1140,Z5042,Z1140,Z1140⟩,⟨Z1849,(R Z5725 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z7154,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z510,Z4130,Z510,Z510⟩,⟨Z1350,Z5178,Z1350,Z1350⟩,⟨Z2003,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2003,Z2003⟩,⟨(R u126 Z2768 126),(R (R Z7445 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z671,Z4346,Z671,Z671⟩,⟨(R Z1464 u124 124),Z5334,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2212,(R (R Z6783 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z7741,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,(R Z4929 u103 103),Z1004,Z1004⟩,⟨Z1737,(R Z5560 u103 103),Z1737,Z1737⟩,⟨(R u109 Z2359 109),Z7009,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3741,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1186,Z5088,Z1186,Z1186⟩,⟨Z1866,Z5802,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z548,Z4163,Z548,Z548⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨(R u45 Z2090 45),Z6362,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4403,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5385,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2238,Z6842,Z2238,Z2238⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3589,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1035,Z4961,Z1035,Z1035⟩,⟨Z1800,Z5618,Z1800,Z1800⟩,⟨(R u109 Z2412 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3821,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u8 Z1209 8),Z5109,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1943,Z6002,Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z573,Z4219,Z573,Z573⟩,⟨Z1415,Z5248,Z1415,Z1415⟩,⟨Z2160,Z6534,Z2160,Z2160⟩,⟨(R u113 Z2927 113),(R Z7567 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z894,Z4516,Z894,Z894⟩,⟨(R u93 Z1528 93),Z5437,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2258 60),Z6907,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z4592 u103 103),Z958,Z958⟩,⟨(R u93 Z1590 93),(R Z5483 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2299 45),Z6952,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,Z5002,Z1107,Z1107⟩,⟨Z1832,(R Z5682 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2506 113),Z7120,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,⟨Z1327,Z5148,Z1327,Z1327⟩,⟨Z1976,Z6142,Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4318,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1442,Z5293,Z1442,Z1442⟩,⟨Z2186,(R Z6736 u88 88),Z2186,Z2186⟩,⟨(R u127 Z3044 127),Z7688,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z4906,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),(R Z6977 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z298,Z3710,Z298,Z298⟩,⟨(R Z1145 u88 88),Z5062,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,Z5733,Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,⟨Z1356,Z5197,Z1356,Z1356⟩,⟨(R u8 Z2034 8),(R (R Z6310 u16 16) u80 80),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2773 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4352,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),Z5352,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2219,(R (R Z6787 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u60 Z3072 60),Z7751,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1008,Z4940,Z1008,Z1008⟩,⟨Z1755,Z5587,Z1755,Z1755⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7019,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z352 u103 103),Z3760,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1192,Z5092,Z1192,Z1192⟩,⟨Z1870,Z5883,Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z556,Z4172,Z556,Z556⟩,⟨Z1395,Z5225,Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6390,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2831 127),Z7490,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4431,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5403,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,(R (R Z6886 u16 16) u80 80),Z2243,Z2243⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z165,Z3595,Z165,Z165⟩,⟨Z1039,Z4970,Z1039,Z1039⟩,⟨Z1815,(R Z5627 u103 103),Z1815,Z1815⟩,⟨Z2435,(R (R Z7076 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u8 Z1218 8),Z5118,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1948,Z6022,Z1948,Z1948⟩,⟨(R u113 Z2613 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z581,Z4227,Z581,Z581⟩,⟨Z1419,Z5258,Z1419,Z1419⟩,⟨Z2165,Z6570,Z2165,Z2165⟩,⟨(R Z2942 u125 125),Z7590,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z908,(R Z4524 u103 103),Z908,Z908⟩,⟨(R u93 Z1532 93),Z5445,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2269,Z6922,Z2269,Z2269⟩,Z3392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29045 ok29045)
