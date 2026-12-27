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
private def s42541 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7852564533) (lf 127552879132686) (lf 286739)) (node (lf 1351843) (lf 810737553325326360) (lf 1351843) (lf 1351843)) (node (lf 1007667) (lf 7527082313574408159256) (lf 1007667) (lf 1007667)) (node (lf 103367511432038389123694614) (lf 8265006131814288850990) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 4899282953) (lf 1024097) (lf 7969741119849947774998) (lf 4899282953)) (node (lf 15637881001) (lf 819741998096760862) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 8264925057125391384604) (lf 1663171) (lf 1663171)) (node (lf 679963) (lf 8265060184905422045248) (lf 679963) (lf 679963))) (node (node (lf 10134659219) (lf 3391789) (lf 135256305746036) (lf 10134659219)) (node (lf 12953428137) (lf 1008913530592428078) (lf 12953428137) (lf 12953428137)) (node (lf 119311039013061) (lf 7379508364282998194206) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925349) (lf 1098968476816801819) (lf 1925349) (lf 1925349))) (node (node (lf 48929945346057) (lf 3391829) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 1008922875703066708) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436448841) (lf 8265060171711282511912) (lf 5436448841) (lf 5436448841)) (node (lf 15906726091) (lf 78074720927756) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 7158066364012550996100) (lf 2023543) (lf 7305793436785970806798) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1008913529116033048) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 8265042148516679974936) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 7379517383576880857140) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 13624254603) (lf 3211529) (lf 101166210285606) (lf 13624254603)) (node (lf 59926403964965) (lf 783718705078321192) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 7822284264148849655836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321741) (lf 8265096220299510841420) (lf 6510321741) (lf 6510321741))) (node (node (lf 99516339626131) (lf 3359031) (lf 8707745999584586399782) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 1135006073083625524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663051) (lf 7527172388865490616350) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 6051171642093026263048) (lf 7852597349) (lf 7852597349))) (node (node (lf 101715094446217) (lf 3490139) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 7084252369413516525592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7718215763) (lf 7379508371979579588652) (lf 7718215763) (lf 7718215763)) (node (lf 15906726061) (lf 101164465455116) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11074117765) (lf 7986815033) (lf 114359142055956) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 819744752848519196) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12684992669) (lf 7084261378811794538524) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332377) (lf 8265060178308352278580) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112711552966797) (lf 3424537) (lf 135252279214136) (lf 112711552966797)) (node (lf 12684992653) (lf 878297596391964716) (lf 12684992653) (lf 12684992653)) (node (lf 48933166964805) (lf 9298122869240100470812) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353229) (lf 9395462156) (lf 16980353229) (lf 16980353229))) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 8560262128882793775160) (lf 7822230220957683957892)) (node (lf 134702591025331) (lf 954868685058244672) (lf 134702591025331) (lf 134702591025331)) (node (lf 100344827939107644646129676) (lf 7895981175048344272936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845))) (node (node (lf 1269907) (lf 3309929) (lf 1269907) (lf 1269907)) (node (lf 3825639465) (lf 7895918115857467949080) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 9298023798844391161900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 8707610877302113878028) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11208302727) (lf 8389566573) (lf 7674728321559367811092) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 963877533110681628) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12819292319) (lf 6420241642551826022428) (lf 12819292319) (lf 12819292319)) (node (lf 123709622395033) (lf 7822338321638029361206) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 86871016292486) (lf 3195173) (lf 127557308317776) (lf 86871016292486)) (node (lf 11745452175) (lf 1008913530458210348) (lf 11745452175) (lf 11745452175)) (node (lf 48933703852041) (lf 7379472335485979164702) (lf 48933703852041) (lf 48933703852041)) (node (lf 1843297) (lf 13153894427) (lf 1843297) (lf 1843297))) (node (node (lf 118209782161559) (lf 3424585) (lf 8707908145663846449220) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 963880277192015939) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707854107422429315212) (lf 8264952085320225423400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911015) (lf 9002758780282980319240) (lf 16040911015) (lf 16040911015))) (node (node (lf 10551816850382935736334) (lf 3375485) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7084382990303170461848) (lf 7822194189957278826520) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8117540287063797563540) (lf 7084360467899201519662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 8707908114877520871436) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1204357) (lf 139104664576181) (lf 135249460641806) (lf 1204357)) (node (lf 1351717) (lf 864780748853870616) (lf 1351717) (lf 1351717)) (node (lf 1548467) (lf 7379517368183718068248) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 8265042160611307880494) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110511187370117) (lf 3187075) (lf 7969885235038023893014) (lf 110511187370117)) (node (lf 1400875) (lf 900806791725080606) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 7527082315773431414812) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827037) (lf 9298113881832055013440) (lf 1827037) (lf 1827037))) (node (node (lf 14161207443) (lf 3359023) (lf 7969822192339821985828) (lf 14161207443)) (node (lf 105564794618024) (lf 864790095440904244) (lf 105564794618024) (lf 105564794618024)) (node (lf 119310502109321) (lf 9297969747952281223198) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925351) (lf 972885282054144068) (lf 1925351) (lf 1925351))) (node (node (lf 48932092846089) (lf 3539285) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015777091735) (lf 1135023662652096579) (lf 105015777091735) (lf 105015777091735)) (node (lf 663625) (lf 8265105207707556298792) (lf 663625) (lf 663625)) (node (lf 1071986469458493610) (lf 7969633027961332547596) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483101701) (lf 16577781975) (lf 7969885230639977381902) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 711654507528044572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 9298077831044803428376) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 7527136372163099492404) (lf 1777753) (lf 1777753))) (node (node (lf 1155085) (lf 3375377) (lf 127554489745446) (lf 1155085)) (node (lf 11068532865973856059428) (lf 864783498371137576) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8412670172895966150788) (lf 7527172387765978988572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369941) (lf 9298167931624653324364) (lf 8389369941) (lf 8389369941))) (node (node (lf 117108525703317) (lf 3506487) (lf 7674728341350577111096) (lf 117108525703317)) (node (lf 29140480991253) (lf 954863182198366262) (lf 29140480991253) (lf 29140480991253)) (node (lf 15772246155) (lf 7822338308443889827870) (lf 15772246155) (lf 15772246155)) (node (lf 7315693637) (lf 8559928836122088685576) (lf 7315693637) (lf 7315693637))) (node (node (lf 828746454143238280) (lf 3408225) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 7895909108658213191704) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 118756651761676) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13221798021) (lf 958521) (lf 134150351650836) (lf 13221798021)) (node (lf 1384489) (lf 878307490923020316) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 8265105214304626065460) (lf 6510288921) (lf 6510288921))) (node (node (lf 918828892453707914) (lf 3391773) (lf 127556503011396) (lf 918828892453707914)) (node (lf 1433647) (lf 864785690951942188) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 6715371534432717832222) (lf 57729796874311) (lf 57729796874311)) (node (lf 6510338135) (lf 10403037198) (lf 6510338135) (lf 6510338135))) (node (node (lf 47830836387863) (lf 3178821) (lf 9076843020541638803512) (lf 47830836387863)) (node (lf 103916265447589) (lf 963875879145463872) (lf 103916265447589) (lf 103916265447589)) (node (lf 112713566560397) (lf 6715398561528040243240) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944167) (lf 127552476479496) (lf 7449944167) (lf 7449944167))) (node (node (lf 10478164980977407000588) (lf 3309933) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543129) (lf 6641584554839210524696) (lf 4362543129) (lf 4362543129)) (node (lf 119311307530437) (lf 8265042159511796252716) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040943791) (lf 7674674273965792755724) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13355835527) (lf 139104664527037) (lf 8560262109091584475156) (lf 13355835527)) (node (lf 12416524455) (lf 1134996726765027356) (lf 12416524455) (lf 12416524455)) (node (lf 1564831) (lf 7379472334386467536924) (lf 1564831) (lf 1564831)) (node (lf 977398781112287384) (lf 7896161326730020814902) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 783713206178758790) (lf 3326245) (lf 135253889826896) (lf 783713206178758790)) (node (lf 16040452263) (lf 819750800632234030) (lf 16040452263) (lf 16040452263)) (node (lf 99135164195684672269221896) (lf 8264916051025648255006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 12986944728738600517712) (lf 13288824902) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 118208171532423) (lf 3375437) (lf 8560262136579375169606) (lf 118208171532423)) (node (lf 31339772796967) (lf 1135017065582231619) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449747527) (lf 8264961092519480180776) (lf 7449747527) (lf 7449747527)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841))) (node (node (lf 86441664369572064459407374) (lf 3473789) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 6641611576436974796824) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834291348) (lf 7896017207143898185774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 6789068429939049660430) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204359) (lf 139104664330421) (lf 9002749776382260445198) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 918823944382414872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564843) (lf 7379562404179991855128) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 8265060175009817395246) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 900812293645844612) (lf 3326211) (lf 108862657576996) (lf 900812293645844612)) (node (lf 11745468587) (lf 963857187447791646) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 7084369465202851627036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827027) (lf 7822338331533634011208) (lf 1827027) (lf 1827027))) (node (node (lf 29139004497941) (lf 3506479) (lf 7969885242734605287460) (lf 29139004497941)) (node (lf 7717953587) (lf 918833290969448500) (lf 7717953587) (lf 7717953587)) (node (lf 128107132035209) (lf 8264961087021922041886) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990891) (lf 1044953871208480856) (lf 1990891) (lf 1990891))) (node (node (lf 10330573028832560988168) (lf 3473751) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669463) (lf 1135024762163740739) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510223433) (lf 7084333445201925619756) (lf 6510223433) (lf 6510223433)) (node (lf 59930162339885) (lf 7231790286609372577804) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 2483200005) (lf 974965) (lf 9002983963562884136974) (lf 2483200005)) (node (lf 30239724199943) (lf 774708756574732316) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107741) (lf 8265105198911463276568) (lf 8389107741) (lf 8389107741)) (node (lf 48934106603545) (lf 9298023803242437673012) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 3020136461) (lf 3490065) (lf 107764488110136) (lf 3020136461)) (node (lf 11611234469) (lf 918826693899681832) (lf 11611234469) (lf 11611234469)) (node (lf 118210990497927) (lf 9298059818845317169180) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389369885) (lf 9298167937122211463254) (lf 8389369885) (lf 8389369885))) (node (node (lf 99516339626117) (lf 3440955) (lf 9002893914660080746552) (lf 99516339626117)) (node (lf 64325255864357) (lf 1135007172595253302) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928820162629) (lf 7896161313535881281566) (lf 59928820162629) (lf 59928820162629)) (node (lf 6778560549) (lf 7674512142180183867400) (lf 6778560549) (lf 6778560549))) (node (node (lf 972878684850667656) (lf 3514795) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543159) (lf 6346391613663047041048) (lf 4362543159) (lf 4362543159)) (node (lf 64327135158341) (lf 7822239236948668891180) (lf 64327135158341) (lf 64327135158341)) (node (lf 15906480301) (lf 134149814779916) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2617319431) (lf 860249) (lf 7231952420594004721684) (lf 2617319431)) (node (lf 31338833174537) (lf 918823944650850332) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228309039) (lf 6420223628153316507676) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764553) (lf 7527136373262611120182) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 3154370575) (lf 3522845) (lf 114362497499206) (lf 3154370575)) (node (lf 61027123585063) (lf 900827139401121836) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259986953) (lf 7822176178857304195102) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376054815) (lf 10403086356) (lf 6376054815) (lf 6376054815))) (node (node (lf 87421443301523) (lf 3293509) (lf 8560181070686570725444) (lf 87421443301523)) (node (lf 134702591025317) (lf 1008911876090257472) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912724033677) (lf 7822203205952626606120) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798631) (lf 135249057988616) (lf 7986798631) (lf 7986798631))) (node (node (lf 103914386137229) (lf 3539315) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974297) (lf 7527028270378879615000) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007239381) (lf 8265060173910305767468) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040927441) (lf 9002893890470824935436) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 7305658333200028598407) (lf 139104060407996) (lf 101165136543766) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 878294296917508126) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953559225) (lf 8264916049926136627228) (lf 12953559225) (lf 12953559225)) (node (lf 761939) (lf 9298167919530025418806) (lf 761939) (lf 761939))) (node (node (lf 5435924489) (lf 3309863) (lf 135254426697816) (lf 5435924489)) (node (lf 131403384971407) (lf 864786790463569966) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147973) (lf 7084333437505344225310) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714764496) (lf 15570526312) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7896026205551489900690) (lf 3490125) (lf 9002983999846767853648) (lf 7896026205551489900690)) (node (lf 65424767508503) (lf 963882476215304259) (lf 65424767508503) (lf 65424767508503)) (node (lf 7449665551) (lf 8265006128515753967656) (lf 7449665551) (lf 7449665551)) (node (lf 15638257865) (lf 7969885227341442498568) (lf 15638257865) (lf 15638257865))) (node (node (lf 999886538786652302) (lf 702645109250031640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499755) (lf 7527055291976643887128) (lf 499755) (lf 499755)) (node (lf 48934106488855) (lf 7379517380278345973806) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019665060905138) (lf 8559964868217642598414) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1335435) (lf 1135041812513849524) (lf 7674674275065304383502) (lf 1335435)) (node (lf 99517413531813) (lf 954846689523949592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1400987) (lf 8265006119719660945432) (lf 1400987) (lf 1400987)) (node (lf 135804653068439) (lf 8265105211006091182126) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1138699) (lf 3514795) (lf 129753378816036) (lf 1138699)) (node (lf 15772016811) (lf 1134996726899245086) (lf 15772016811) (lf 15772016811)) (node (lf 125908377215173) (lf 8264961085922410414108) (lf 125908377215173) (lf 125908377215173)) (node (lf 1663131) (lf 9298113886230101524552) (lf 1663131) (lf 1663131))) (node (node (lf 46732801187861) (lf 3424565) (lf 8560118003799113007142) (lf 46732801187861)) (node (lf 12148170899) (lf 963869282075697204) (lf 12148170899) (lf 12148170899)) (node (lf 8560226109437932765320) (lf 7822284265248361283614) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819))) (node (node (lf 119307280507029) (lf 3359067) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 5829873772398985314328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206729) (lf 7895990184446622285868) (lf 15101206729) (lf 15101206729)) (node (lf 13429788191944845393964) (lf 82472767504396) (lf 13429788191944845393964) (lf 13429788191944845393964)))) (node (node (node (lf 10000343173) (lf 974953) (lf 91269397528596) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 783712101566103580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980123837) (lf 6346391615862070296604) (lf 16980123837) (lf 16980123837)) (node (lf 48934106505241) (lf 8265042163909842763828) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 95118293049483) (lf 3211543) (lf 127555697705016) (lf 95118293049483)) (node (lf 130303739125901) (lf 1134999476013858856) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 9298077833243826683932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101304989) (lf 972862740790706184) (lf 15101304989) (lf 15101304989))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 8560181064089500958776) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 900827140743299136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114947140) (lf 9298122870339612098590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445))) (node (node (lf 221203) (lf 3309923) (lf 221203) (lf 221203)) (node (lf 35737953542185) (lf 7084261376612771282968) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327403610133) (lf 7527136367765052981292) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764917767) (lf 13872483031964266987576) (lf 8560117993903508357140) (lf 4764917767)) (node (lf 57728185999397) (lf 954848888547205148) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 7822176177757792567324) (lf 12953575599) (lf 12953575599)) (node (lf 119311441666201) (lf 7527172402059630149686) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 3154370575) (lf 3473695) (lf 130855172161606) (lf 3154370575)) (node (lf 11142328842320922066958) (lf 963864889196724268) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333745221) (lf 6420241643651337650206) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101321375) (lf 11141341222) (lf 15101321375) (lf 15101321375))) (node (node (lf 100615985504407) (lf 3293511) (lf 7969930296323065118788) (lf 100615985504407)) (node (lf 134702322458773) (lf 1135014321366990912) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898132676) (lf 7084360464600666636328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863))) (node (node (lf 990895282651873428) (lf 3449251) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288703145) (lf 6715389545532692463640) (lf 106115288703145) (lf 106115288703145)) (node (lf 134704738771093) (lf 8265105209906579554348) (lf 134704738771093) (lf 134704738771093)) (node (lf 1941713) (lf 8560226075896518934540) (lf 1941713) (lf 1941713)))) (node (node (node (lf 4899020807) (lf 16510730430) (lf 130851950936086) (lf 4899020807)) (node (lf 101716168319113) (lf 783713201077731358) (lf 101716168319113) (lf 101716168319113)) (node (lf 614467) (lf 7084333436405832597532) (lf 614467) (lf 614467)) (node (lf 1007711) (lf 8265042170506912530496) (lf 1007711) (lf 1007711))) (node (node (lf 149538950201352) (lf 3424553) (lf 130857722298476) (lf 149538950201352)) (node (lf 1433773) (lf 954858784151855150) (lf 1433773) (lf 1433773)) (node (lf 114912455614601) (lf 7895990176750040891422) (lf 114912455614601) (lf 114912455614601)) (node (lf 123709823844560) (lf 16509747227) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1253401) (lf 3440975) (lf 9076843038133824847960) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1135019267223158860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12322920488879407054862) (lf 8265042157312772997160) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15638012073) (lf 9002947931467330224136) (lf 15638012073) (lf 15638012073))) (node (node (lf 303139) (lf 756694357796782104) (lf 303139) (lf 303139)) (node (lf 516139) (lf 9297942723055982067736) (lf 516139) (lf 516139)) (node (lf 103366625961301253300994070) (lf 7379562416274619760686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415221) (lf 107761669537806) (lf 68727329415221) (lf 68727329415221)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7852433461) (lf 129751902421006) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 810731500307120152) (lf 1368227) (lf 1368227)) (node (lf 352283) (lf 8264952076524132401176) (lf 352283) (lf 352283)) (node (lf 119311441748167) (lf 9298023799943902789678) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 79791760605869319544422404) (lf 1024065) (lf 7231952421693516349462) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 864780749256523806) (lf 15637749897) (lf 15637749897)) (node (lf 1728707) (lf 9297942725255005323292) (lf 1728707) (lf 1728707)) (node (lf 1007691) (lf 9298077853035035983936) (lf 1007691) (lf 1007691))) (node (node (lf 12013707411) (lf 3440941) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 1417385) (lf 1135002774548742190) (lf 1417385) (lf 1417385)) (node (lf 128107132035269) (lf 7527082316872943042590) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 936849882931986459) (lf 1990885) (lf 1990885))) (node (node (lf 31337759285257) (lf 3424597) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957911) (lf 1008922871206674499) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 9298077839840896450600) (lf 6510223437) (lf 6510223437)) (node (lf 15906726059) (lf 6051171644292049518604) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1089541) (lf 7986667575) (lf 7674728318260832927758) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1134996726496591896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 9298059816646293913624) (lf 4362575901) (lf 4362575901)) (node (lf 9076770979996205891734) (lf 8264961099116549947444) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 11476787339) (lf 3293449) (lf 108862791794726) (lf 11476787339)) (node (lf 59927477723173) (lf 878297596123529256) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 7896071240443822080028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389402717) (lf 9298113888429124780108) (lf 8389402717) (lf 8389402717))) (node (node (lf 117108525670547) (lf 3408183) (lf 8560226090190170095654) (lf 117108525670547)) (node (lf 1482805) (lf 1135006070465912884) (lf 1482805) (lf 1482805)) (node (lf 630859) (lf 7822320294045380313118) (lf 630859) (lf 630859)) (node (lf 7047258181) (lf 6124958618387998687240) (lf 7047258181) (lf 7047258181))) (node (node (lf 119307280490633) (lf 3539291) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 7379400274593406222360) (lf 1515577) (lf 1515577)) (node (lf 5704933395) (lf 7527082324569524437036) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639757) (lf 107761535320076) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 13221601413) (lf 7986683961) (lf 118757188632596) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 819740898585133084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091053) (lf 7379409283991684235292) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 9298077846437966217268) (lf 5973385289) (lf 5973385289))) (node (node (lf 774704907278172292) (lf 3473689) (lf 108864805060676) (lf 774704907278172292)) (node (lf 15906218125) (lf 810742501865848876) (lf 15906218125) (lf 15906218125)) (node (lf 57729259987013) (lf 9298167905236374257692) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832738461) (lf 10403020812) (lf 14832738461) (lf 14832738461))) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 9002983986652628320312) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 954868679756505152) (lf 99517816152213) (lf 99517816152213)) (node (lf 100344827939109294114897932) (lf 8264916056523206393896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547813) (lf 108860778528776) (lf 16443547813) (lf 16443547813))) (node (node (lf 1269899) (lf 3342697) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 8264852997332330070040) (lf 3825639449) (lf 3825639449)) (node (lf 102762974708232082422267924) (lf 7527172396562072010796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958119) (lf 9002758782482003574796) (lf 1958119) (lf 1958119)))) (node (node (node (lf 13355786375) (lf 8389501021) (lf 7969876226739257507860) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 1008895937198424092) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1564855) (lf 6641602571436743295004) (lf 1564855) (lf 1564855)) (node (lf 1008925627905638600) (lf 7896125297933001785398) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 95667109314694) (lf 3227941) (lf 129756331606096) (lf 95667109314694)) (node (lf 16040452267) (lf 1135001675037114412) (lf 16040452267) (lf 16040452267)) (node (lf 57729796874249) (lf 7527046288075924013086) (lf 57729796874249) (lf 57729796874249)) (node (lf 6510321753) (lf 13154607172) (lf 6510321753) (lf 6510321753))) (node (node (lf 100615985488019) (lf 3457353) (lf 9003074065242245660740) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 1008916274136809539) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854109071898083468) (lf 9297969753449839362088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781959) (lf 7674674271766769500168) (lf 16577781959) (lf 16577781959))) (node (node (lf 10551960965571011592206) (lf 3391869) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992488) (lf 7895981166252251250712) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9003002018649834406036) (lf 7379508373079091216430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111830139851395719213236274) (lf 9003056020057410568204) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1335429) (lf 134706483601589) (lf 6125057700878335901710) (lf 1335429)) (node (lf 29140078370853) (lf 864774695835664408) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548459) (lf 7527091320773662916632) (lf 1548459) (lf 1548459)) (node (lf 122610110881943) (lf 9298059828740921819182) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 110512261243017) (lf 3195139) (lf 8781623039076013375510) (lf 110512261243017)) (node (lf 3154485291) (lf 918823944785068062) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 7896017197248293535772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810643) (lf 8265105220901695832128) (lf 1810643) (lf 1810643))) (node (node (lf 7748434236364146507923) (lf 3408175) (lf 8560118002699601379364) (lf 7748434236364146507923)) (node (lf 1466419) (lf 864790088998453300) (lf 1466419) (lf 1466419)) (node (lf 128106595131529) (lf 7084369466302363254814) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887))) (node (node (lf 10330428896601853558792) (lf 3359063) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802505339063) (lf 1008923970718318659) (lf 135802505339063) (lf 135802505339063)) (node (lf 794705) (lf 9298122875837170237480) (lf 794705) (lf 794705)) (node (lf 1941613) (lf 9002650696090946486284) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 7969930266636251168782) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 878288799225069596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 7896161310237346398232) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348821) (lf 7822284277342989189172) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1946263563) (lf 3408145) (lf 129753513033766) (lf 1946263563)) (node (lf 11068532857727317475340) (lf 878307491728326696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1630279) (lf 7822320292945868685340) (lf 1630279) (lf 1630279)) (node (lf 6241820701) (lf 8265105231896812109908) (lf 6241820701) (lf 6241820701))) (node (node (lf 99516071190661) (lf 3522871) (lf 7969876246530466807864) (lf 99516071190661)) (node (lf 64324987412517) (lf 963870381587324982) (lf 64324987412517) (lf 64324987412517)) (node (lf 1053954476615417994) (lf 7896125284738862252062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315693605) (lf 8707502788712033533960) (lf 7315693605) (lf 7315693605))) (node (node (lf 972861642219094152) (lf 3440993) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655861) (lf 8264843990133075312664) (lf 3825655861) (lf 3825655861)) (node (lf 14430134419) (lf 7084369473998944649260) (lf 14430134419) (lf 14430134419)) (node (lf 15906676909) (lf 127552744914956) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1105927) (lf 7852597337) (lf 135249863294996) (lf 1105927)) (node (lf 31338833174565) (lf 900809546141335580) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 8264852999531353325596) (lf 4362592311) (lf 4362592311)) (node (lf 5973286937) (lf 9298122882434240004148) (lf 5973286937) (lf 5973286937))) (node (node (lf 7527046286980775231620) (lf 3440925) (lf 129755526299716) (lf 7527046286980775231620)) (node (lf 25841409253391) (lf 878307491996762156) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 7084306415907579953182) (lf 44535120453641) (lf 44535120453641)) (node (lf 794719) (lf 9530466318) (lf 794719) (lf 794719))) (node (node (lf 47832447000599) (lf 3195205) (lf 9076897063737167347768) (lf 47832447000599)) (node (lf 103916265447573) (lf 963877535526600768) (lf 103916265447573) (lf 103916265447573)) (node (lf 130305886871693) (lf 7084333443002902364200) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274567) (lf 129751499767816) (lf 7047274567) (lf 7047274567))) (node (node (lf 10478164998020038606868) (lf 3342701) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825541145) (lf 6715371531134182948888) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 9298059827641410191404) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040960233) (lf 8707691942095406694412) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 11208417415) (lf 139104597410012) (lf 8707836061681529323540) (lf 11208417415)) (node (lf 11342766217) (lf 1134992876326379548) (lf 11342766217) (lf 11342766217)) (node (lf 1581121) (lf 7527046286976412385308) (lf 1581121) (lf 1581121)) (node (lf 1008925627905540248) (lf 8265096208204882935862) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1006739465) (lf 3162407) (lf 127557845188696) (lf 1006739465)) (node (lf 16040452239) (lf 819750794189783086) (lf 16040452239) (lf 16040452239)) (node (lf 99135754527527676485877768) (lf 9297933719155262193694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 123710025179345) (lf 13288562758) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 118209782210711) (lf 3391821) (lf 9002983994349209714758) (lf 118209782210711)) (node (lf 34638441930791) (lf 954875282128011340) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436399631) (lf 7379562412976084877352) (lf 5436399631) (lf 5436399631)) (node (lf 7047274537) (lf 7969876220142187741192) (lf 7047274537) (lf 7047274537))) (node (node (lf 105014031999119) (lf 3539325) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845361676440) (lf 6715398552731947221016) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1761367) (lf 8264952088618760306734) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 82472901722126) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335431) (lf 134705544077493) (lf 6789149494732342476814) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 918817891968114712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564827) (lf 7527136356769936703512) (lf 1564827) (lf 1564827)) (node (lf 135804116164807) (lf 9298077843139431333934) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 114360215797796) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 1008895937332641822) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 7379517370382741323804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827019) (lf 8265060189303468556360) (lf 1827019) (lf 1827019))) (node (node (lf 46731190542357) (lf 3522863) (lf 9003056033251550101540) (lf 46731190542357)) (node (lf 3691405331) (lf 954862087988478004) (lf 3691405331) (lf 3691405331)) (node (lf 128107668906121) (lf 9297978755151535980574) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925315) (lf 5460866824533992112136) (lf 1925315) (lf 1925315))) (node (node (lf 10330573028832560971784) (lf 3490135) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135801968418967) (lf 1135030262339436640) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556937) (lf 7379481350381815316524) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792233005) (lf 7305577262904345001996) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 4630683653) (lf 7986913385) (lf 9003056021156922195982) (lf 4630683653)) (node (lf 56628540203047) (lf 774704902311346204) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 9298122867041077215256) (lf 12953559221) (lf 12953559221)) (node (lf 6510288983) (lf 7527172400960118521908) (lf 6510288983) (lf 6510288983))) (node (node (lf 5167620109) (lf 3522833) (lf 108863999754296) (lf 5167620109)) (node (lf 11611234445) (lf 918841537642201128) (lf 11611234445) (lf 11611234445)) (node (lf 1035945575462789314) (lf 7822338307344378200092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305045) (lf 10402988040) (lf 15101305045) (lf 15101305045))) (node (node (lf 117108525670533) (lf 3473723) (lf 9076680890955053170744) (lf 117108525670533)) (node (lf 64324987297813) (lf 1135007169977540662) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709733) (lf 8707529810309797806088) (lf 15906709733) (lf 15906709733))) (node (node (lf 972878684850651272) (lf 3539297) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339772715033) (lf 6420178589958019465240) (lf 31339772715033) (lf 31339772715033)) (node (lf 46734814781461) (lf 8264961094718503436332) (lf 46734814781461) (lf 46734814781461)) (node (lf 130307497500845) (lf 135249326424076) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4764803079) (lf 860217) (lf 7305739396888977145876) (lf 4764803079)) (node (lf 57728185999399) (lf 918820090991370268) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228309023) (lf 7084306414808068325404) (lf 4228309023) (lf 4228309023)) (node (lf 119311441764505) (lf 7896071254737473241142) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 253967) (lf 3359007) (lf 118760544075846) (lf 253967)) (node (lf 61026049777679) (lf 918828892922937388) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852101) (lf 7895963155152276619294) (lf 48933703852101) (lf 48933703852101)) (node (lf 778271) (lf 10403102742) (lf 778271) (lf 778271))) (node (node (lf 100615582834835) (lf 3342661) (lf 8707755023276515573828) (lf 100615582834835)) (node (lf 134702591025301) (lf 1008913531800387648) (lf 134702591025301) (lf 134702591025301)) (node (lf 130306155323533) (lf 7895990182247599030312) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 121506572181645) (lf 3252619) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719529) (lf 8264898033328603856920) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510599237781) (lf 9298077842039919706156) (lf 121510599237781) (lf 121510599237781)) (node (lf 1958121) (lf 7674737324360576057356) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1122313) (lf 1139544861982818492) (lf 108861718052886) (lf 1122313)) (node (lf 12416524453) (lf 774708756708950046) (lf 12416524453) (lf 12416524453)) (node (lf 106115624304824) (lf 9297933718055750565916) (lf 106115624304824) (lf 106115624304824)) (node (lf 761931) (lf 7527172407557188288576) (lf 761931) (lf 761931))) (node (node (lf 149534520999944) (lf 3326247) (lf 129757942218856) (lf 149534520999944)) (node (lf 131403384938639) (lf 878307492130979886) (lf 131403384938639) (lf 131403384938639)) (node (lf 110514274869385) (lf 7379481342685233922078) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709958095064) (lf 15838961772) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7896026202252887867526) (lf 3539277) (lf 9003056057440805912656) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 1008918477656555596) (lf 30239992635415) (lf 30239992635415)) (node (lf 12322920488879407054918) (lf 9298023796645367906344) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15638257833) (lf 8560181037701221892104) (lf 15638257833) (lf 15638257833))) (node (node (lf 999903581552459926) (lf 878287699444989976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499739) (lf 7822203197156533583896) (lf 499739) (lf 499739)) (node (lf 65426915254295) (lf 7527091332868290822190) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 90169483231246) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597579) (lf 1103514964915290292) (lf 7969822180245194080270) (lf 1597579)) (node (lf 99517145063557) (lf 963853888912908312) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 9298023787849274884120) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 135804116066455) (lf 9298122879135705120814) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 130852890460196) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 1134993975838007326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 9297978754052024352796) (lf 117111478853765) (lf 117111478853765)) (node (lf 999920077649821850) (lf 8265105225299742343240) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 83418980840614172431630340) (lf 3473717) (lf 9002839861568947552294) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 1008905283517022260) (lf 16308936883) (lf 16308936883)) (node (lf 8560262138234951729288) (lf 7896071241543333707806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 9002641686692668473352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 101715094462601) (lf 3391835) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 6346382606463792283672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159329734856) (lf 8264925065921484406828) (lf 123159329734856) (lf 123159329734856)) (node (lf 13429788191944442740780) (lf 6789077436038792790028) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 11074084997) (lf 974937) (lf 101165002326036) (lf 11074084997)) (node (lf 100617059377319) (lf 878297595318222876) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 6420178592157042720796) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 9298059832039456702516) (lf 5973401625) (lf 5973401625))) (node (node (lf 112710479093899) (lf 3277079) (lf 129754720993336) (lf 112710479093899)) (node (lf 12684992677) (lf 1134999473396146216) (lf 12684992677) (lf 12684992677)) (node (lf 1035945575395639430) (lf 8265096193911231774748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 14832804045) (lf 1044920334828765192) (lf 14832804045) (lf 14832804045))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 9002902921859335503928) (lf 7822122132367603810436)) (node (lf 93091568025198314593222676) (lf 918839888039215168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344237589254090412032012) (lf 9298167906335885885470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413))) (node (node (lf 221195) (lf 3342691) (lf 221195) (lf 221195)) (node (lf 35737953542169) (lf 7379409281792660979736) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327135043605) (lf 7822284272944942678060) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449960495) (lf 6789149493632830849036) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 4765048839) (lf 1024123) (lf 8707691946493453205524) (lf 4765048839)) (node (lf 57727112224777) (lf 954870333855924252) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 7895963154052764991516) (lf 12953575583) (lf 12953575583)) (node (lf 123709622493385) (lf 7896107283534492270646) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 96217938911371) (lf 3490079) (lf 134153707094086) (lf 96217938911371)) (node (lf 11142328850567594852366) (lf 963864884029186092) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933166948361) (lf 6641602572536254922782) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827031) (lf 12348489755) (lf 1827031) (lf 1827031))) (node (node (lf 118208171548823) (lf 3342663) (lf 8560226106682844512324) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 918844280247222339) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117504253868195217548) (lf 7379508369780556333096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257831) (lf 9002749773083725561864) (lf 15638257831) (lf 15638257831))) (node (node (lf 990895282651873420) (lf 3506553) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703129) (lf 7084324427007554584600) (lf 106115288703129) (lf 106115288703129)) (node (lf 134705007206549) (lf 9298122878036193493036) (lf 134705007206549) (lf 134705007206549)) (node (lf 1908945) (lf 8707800028486463782924) (lf 1908945) (lf 1908945)))) (node (node (node (lf 1677795333) (lf 16510599358) (lf 135249997512726) (lf 1677795333)) (node (lf 128105521160357) (lf 878297595452440606) (lf 128105521160357) (lf 128105521160357)) (node (lf 680003) (lf 7379481341585722294300) (lf 680003) (lf 680003)) (node (lf 778267) (lf 9298059838636526469184) (lf 778267) (lf 778267))) (node (node (lf 149538950184968) (lf 3457321) (lf 134156257230956) (lf 149538950184968)) (node (lf 12953444521) (lf 963877534318641198) (lf 12953444521) (lf 12953444521)) (node (lf 128107668906183) (lf 8264925058224903012382) (lf 128107668906183) (lf 128107668906183)) (node (lf 876645) (lf 16510050422) (lf 876645) (lf 876645))) (node (node (lf 13745439023113) (lf 3457359) (lf 9076897081329353392216) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 1135019264605519939) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12322920488879407022094) (lf 9298059825442386935848) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1049465172316979368) (lf 8560262102494514708488) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 319523) (lf 774708756306296856) (lf 319523) (lf 319523)) (node (lf 1007679) (lf 6715425574329711493144) (lf 1007679) (lf 1007679)) (node (lf 103367511432038939215151126) (lf 7527136368864564609070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 64329148440629) (lf 108861181181966) (lf 64329148440629) (lf 64329148440629)))))) (node (node (node (node (node (lf 1106053) (lf 68727329169461) (lf 130851414065166) (lf 1106053)) (node (lf 1400995) (lf 819744752580083736) (lf 1400995) (lf 1400995)) (node (lf 94905178124558540946620442) (lf 9297969744653746339864) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415315) (lf 7527172397661583638574) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 110511187370119) (lf 8389402689) (lf 7674674279463350894614) (lf 110511187370119)) (node (lf 128105521160329) (lf 864777994370547742) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 7084360458003596869660) (lf 1613893) (lf 1613893)) (node (lf 614427) (lf 7896161332227578953792) (lf 614427) (lf 614427))) (node (node (lf 14161191059) (lf 3457325) (lf 8560036937906308562980) (lf 14161191059)) (node (lf 1581229) (lf 1135002771931029550) (lf 1581229) (lf 1581229)) (node (lf 114912455598217) (lf 7822230222052832739358) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 936849885817864248) (lf 1876163) (lf 1876163))) (node (node (lf 48929945329673) (lf 3473749) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669491) (lf 1008922877850550356) (lf 135802102669491) (lf 135802102669491)) (node (lf 663629) (lf 8265096200508301541416) (lf 663629) (lf 663629)) (node (lf 16040943819) (lf 6789041407241773760524) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 872488965) (lf 16577880279) (lf 9002893891570336563214) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1134990677303123992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389140541) (lf 7896125281440327368728) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061472918) (lf 9297978767246163886132) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 13624270987) (lf 3326217) (lf 114360350015526) (lf 13624270987)) (node (lf 59926403915789) (lf 810740302842593320) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 8265006121918684200988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321693) (lf 8265105227498765598796) (lf 6510321693) (lf 6510321693))) (node (node (lf 86321931657349) (lf 3424567) (lf 9003056034351061729318) (lf 86321931657349)) (node (lf 31339638579237) (lf 864791194952532022) (lf 31339638579237) (lf 31339638579237)) (node (lf 15772262603) (lf 8265042151815214858270) (lf 15772262603) (lf 15772262603)) (node (lf 7047258149) (lf 6789041405042750504968) (lf 7047258149) (lf 7047258149))) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 7526974227183351070744) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150867) (lf 7896017206044386557996) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 108861046964236) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 11074183301) (lf 958569) (lf 127553281785876) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 864780749122306076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091037) (lf 7526983236581629083676) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 7896161325630509187124) (lf 5973385241) (lf 5973385241))) (node (node (lf 918820095354028164) (lf 3522841) (lf 114362363281476) (lf 918820095354028164)) (node (lf 130303739076749) (lf 819749701120606252) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 6346436652957855711262) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980353181) (lf 9396248588) (lf 16980353181) (lf 16980353181))) (node (node (lf 1237015) (lf 3522881) (lf 9076770962947600744504) (lf 1237015)) (node (lf 134702322573477) (lf 954870336271843392) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724082885) (lf 9297933724652820332584) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 114358336749576) (lf 15369543845) (lf 15369543845))) (node (node (lf 1286173) (lf 3195245) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 9297870665461944008728) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726246480931749908) (lf 7822320301741961707564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911023) (lf 9076545758776975998988) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10134610055) (lf 114852565098911132447113276) (lf 7674737328758622568468) (lf 10134610055)) (node (lf 10920940896786378424328) (lf 1008892084880957468) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12819226783) (lf 6715389547731715719196) (lf 12819226783) (lf 12819226783)) (node (lf 8265118743802991411352) (lf 8265060179407863906358) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 95668115988618) (lf 3260709) (lf 130855843250256) (lf 95668115988618)) (node (lf 12819226791) (lf 1135001672419401772) (lf 12819226791) (lf 12819226791)) (node (lf 57730333745161) (lf 7822194193255813709854) (lf 57730333745161) (lf 57730333745161)) (node (lf 6510321745) (lf 13154345028) (lf 6510321745) (lf 6510321745))) (node (node (lf 118208171532435) (lf 3490121) (lf 7969930297422576746566) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 1008916280780783688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436432455) (lf 7084369471799921393704) (lf 5436432455) (lf 5436432455)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 10551960982613777399830) (lf 3416479) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 8264916047727113371672) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9002984002601856041108) (lf 7527082325669036064814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 9003074034455920082956) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597573) (lf 139104664461525) (lf 6789140487533087719438) (lf 1597573)) (node (lf 29140078338053) (lf 878307490654584856) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548443) (lf 8264961083723387158552) (lf 1548443) (lf 1548443)) (node (lf 135804250415303) (lf 7822338317239982850094) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 756688309476966532) (lf 3219847) (lf 91270471270436) (lf 756688309476966532)) (node (lf 3154468875) (lf 918821190502998046) (lf 3154468875) (lf 3154468875)) (node (lf 97926090784102505085681668) (lf 8264952078723155656732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810635) (lf 9298122889031309770816) (lf 1810635) (lf 1810635))) (node (node (lf 1220629) (lf 3440943) (lf 9002839860469435924516) (lf 1220629)) (node (lf 3691421747) (lf 900818892459933748) (lf 3691421747) (lf 3691421747)) (node (lf 128107668971721) (lf 7379517371482252951582) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892547) (lf 1044943973456347206) (lf 1892547) (lf 1892547))) (node (node (lf 10330573011789929414664) (lf 3408215) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 1008923977362178134) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448841) (lf 9298167911833444024360) (lf 5436448841) (lf 5436448841)) (node (lf 59930564993069) (lf 81373255860236) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 2483134469) (lf 16577650871) (lf 8560226076996030562318) (lf 2483134469)) (node (lf 1368103) (lf 756694358065217564) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 8265096191712208519192) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 7896071253637961613364) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 3020005387) (lf 3440913) (lf 134151559610406) (lf 3020005387)) (node (lf 11068532865973856059404) (lf 900812295390167080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839069255) (lf 7896107269240841109532) (lf 5839069255) (lf 5839069255)) (node (lf 8389369933) (lf 9298122900026426048596) (lf 8389369933) (lf 8389369933))) (node (node (lf 117108257235077) (lf 3359035) (lf 8560172056890246201400) (lf 117108257235077)) (node (lf 33538930286629) (lf 1008906378532118582) (lf 33538930286629) (lf 33538930286629)) (node (lf 1679437) (lf 8265060166213724373022) (lf 1679437) (lf 1679437)) (node (lf 7852564549) (lf 9002650693891923230728) (lf 7852564549) (lf 7852564549))) (node (node (lf 972878684850667668) (lf 3473761) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558569) (lf 9297861658262689251352) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929188018558074372242) (lf 7379517379178834346028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980484301) (lf 129751768203276) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1006706695) (lf 7852597305) (lf 7305649324896429572116) (lf 1006706695)) (node (lf 22542605918217) (lf 900805692213452828) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 9297870667660967264284) (lf 4362592303) (lf 4362592303)) (node (lf 103971162662587912732344344) (lf 9298167918430513791028) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 918828892453707908) (lf 3473693) (lf 134153572876356) (lf 918828892453707908)) (node (lf 61026049810471) (lf 900814494413422636) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745223) (lf 7379454321087469649950) (lf 57730333745223) (lf 57730333745223)) (node (lf 6510338079) (lf 747675606019432462) (lf 6510338079) (lf 6510338079))) (node (node (lf 47832447049751) (lf 3227973) (lf 7674737355146901635140) (lf 47832447049751)) (node (lf 134702859493557) (lf 1008911876090232867) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510062301381) (lf 7379481348182792060968) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535))) (node (node (lf 10478164998020038606860) (lf 3285391) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 7084306412609045069848) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307530389) (lf 7822338316140471222316) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040960209) (lf 9076626823570268815372) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 13355901063) (lf 139104597409980) (lf 90170020102166) (lf 13355901063)) (node (lf 15637749927) (lf 1135014318951071772) (lf 15637749927) (lf 15637749927)) (node (lf 1441187619047702584) (lf 7822194192156302082076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1008925627771322520) (lf 8265105215404137693238) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 5435940877) (lf 3211559) (lf 129756868477016) (lf 5435940877)) (node (lf 96218744414351) (lf 878301994572759086) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614661) (lf 6641611579735509680158) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709890961617) (lf 13959913552) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6715326495144419672198) (lf 3440973) (lf 9003056051943247773766) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 954875276826345539) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449747471) (lf 7527136365566029725736) (lf 7449747471) (lf 7449747471)) (node (lf 7047028777) (lf 8560172030501967134728) (lf 7047028777) (lf 7047028777))) (node (node (lf 122606218043535) (lf 3383707) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 7084333434206809341976) (lf 516157) (lf 516157)) (node (lf 48934106587159) (lf 9297969756748374245422) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 6789077437138304417806) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597575) (lf 1135041812513980628) (lf 7674593210272011567118) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 918841536568459288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 7822284261949826400280) (lf 1466539) (lf 1466539)) (node (lf 135804116164759) (lf 8265096203806836424750) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 900812294652502150) (lf 3449251) (lf 118758262374436) (lf 900812294652502150)) (node (lf 15772000427) (lf 1008893184392585246) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 7527091322972686172188) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826971) (lf 9298077857433082495048) (lf 1826971) (lf 1826971))) (node (node (lf 46732801155093) (lf 3375413) (lf 7231952430489609371686) (lf 46732801155093)) (node (lf 7717969971) (lf 954862082686738484) (lf 7717969971) (lf 7717969971)) (node (lf 8560262142083443769540) (lf 7379562407478526738462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925283) (lf 76974940848136) (lf 1925283) (lf 1925283))) (node (node (lf 84122774184073) (lf 3539287) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 1135030259721961539) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432137) (lf 7527055302971760164908) (lf 14027432137) (lf 14027432137)) (node (lf 13429788191944845590604) (lf 7969660049559096819724) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 4630814725) (lf 7986913369) (lf 7674521155976508391444) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 878296495806578716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 9298167903037351002136) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348761) (lf 7822320306140008218676) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 5167751181) (lf 3522835) (lf 114361557975096) (lf 5167751181)) (node (lf 15906218155) (lf 1008898686447255592) (lf 15906218155) (lf 15906218155)) (node (lf 963880284776317062) (lf 7896125283639350624284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305037) (lf 828747552714588168) (lf 15101305037) (lf 15101305037))) (node (node (lf 117110136348821) (lf 3506491) (lf 7674737348549831868472) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 900825489529700416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 59928820162573) (lf 9298113863140357341214) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443580645) (lf 9002677715489687502856) (lf 16443580645) (lf 16443580645))) (node (node (lf 237595) (lf 3162467) (lf 237595) (lf 237595)) (node (lf 3825655849) (lf 6641539518842936737816) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610181) (lf 9297978762848117375020) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127393965) (lf 7231862344203410636812) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 2617368583) (lf 729145) (lf 7674674278363839266836) (lf 2617368583)) (node (lf 57727112241161) (lf 918841536836894748) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228243487) (lf 7379454319987958022172) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509769) (lf 8265006136212335362102) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 385039) (lf 3408159) (lf 127556637229126) (lf 385039)) (node (lf 11142112669538808283150) (lf 918841537910636588) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729796874309) (lf 8264898036627138740254) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431))) (node (node (lf 118207768879251) (lf 3162439) (lf 9002902928456405270596) (lf 118207768879251)) (node (lf 103915996881045) (lf 1135012670153392192) (lf 103915996881045) (lf 103915996881045)) (node (lf 121509793800333) (lf 8264925063722461151272) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927463) (lf 6789140484234552836104) (lf 16040927463) (lf 16040927463))) (node (node (lf 846763051944411276) (lf 3375481) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719513) (lf 9297915701458217795608) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704738771141) (lf 7896161321232462676012) (lf 134704738771141) (lf 134704738771141)) (node (lf 1958097) (lf 7969885229540465754124) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1677795335) (lf 16577847487) (lf 114359276273686) (lf 1677795335)) (node (lf 11342749833) (lf 878296495940796446) (lf 11342749833) (lf 11342749833)) (node (lf 565315) (lf 6641611578635998052380) (lf 565315) (lf 565315)) (node (lf 1007709) (lf 7822320312737077985344) (lf 1007709) (lf 1007709))) (node (node (lf 1225023080049508360) (lf 3375401) (lf 134155988795496) (lf 1225023080049508360)) (node (lf 8781505959233624260750) (lf 900815587818102830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013063) (lf 7527055295275178770462) (lf 119311039013063) (lf 119311039013063)) (node (lf 123709958095056) (lf 16375513115) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7896026205551489900678) (lf 3359055) (lf 9003074071839315427408) (lf 7896026205551489900678)) (node (lf 93694038668630720082395158) (lf 1008918473160097859) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12322848423588385046542) (lf 7822320299542938452008) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15638241481) (lf 7969930263337716285448) (lf 15638241481) (lf 15638241481))) (node (node (lf 999903581552459918) (lf 711652308504789016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1007677) (lf 7895990173451506008088) (lf 1007677) (lf 1007677)) (node (lf 65426780905495) (lf 8264961095818015064110) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 91268994875406) (lf 8389566579) (lf 8389566579))))) (node (node (node (node (lf 1335443) (lf 9298262528114529304756) (lf 8560117990604973473806) (lf 1335443)) (node (lf 125906229469349) (lf 1008889885857439768) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 7822320290746845429784) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 9298167915131978907694) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9597722763) (lf 3383707) (lf 134151425392676) (lf 9597722763)) (node (lf 1417261) (lf 774711505823563816) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 7379562406379015110684) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810525) (lf 9298122893429356281928) (lf 1810525) (lf 1810525))) (node (node (lf 86321931657363) (lf 3506485) (lf 9076626837863919976486) (lf 86321931657363)) (node (lf 12282388627) (lf 1008905279020490804) (lf 12282388627) (lf 12282388627)) (node (lf 8560262142083443769480) (lf 8265006123018195828766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876069) (lf 5534662808028219293704) (lf 1876069) (lf 1876069))) (node (node (lf 119307280507017) (lf 3440987) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 6641530511643681980440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 9297942734051098345516) (lf 1728595) (lf 1728595)) (node (lf 16980484331) (lf 90169349013516) (lf 16980484331) (lf 16980484331)))) (node (node (node (lf 13221568645) (lf 974905) (lf 107762072190996) (lf 13221568645)) (node (lf 100616656707719) (lf 810737553593761820) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058205) (lf 6641539521041959993372) (lf 12685058205) (lf 12685058205)) (node (lf 53332287332425) (lf 7822338320538517733428) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95118293049477) (lf 3375385) (lf 130854232637496) (lf 95118293049477)) (node (lf 11611185293) (lf 1135014319756378152) (lf 11611185293) (lf 11611185293)) (node (lf 1646665) (lf 9298113862040845713436) (lf 1646665) (lf 1646665)) (node (lf 16980353237) (lf 666609712476880908) (lf 16980353237) (lf 16980353237))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 8560226100085774745656) (lf 7822230220957885309074)) (node (lf 101716973740197) (lf 918839882200670272) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827885064449117683724) (lf 7527046293573482151976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 1286299) (lf 3178857) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 7526983234382605828120) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726248130400632900) (lf 7896071249239915102252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927727) (lf 7231871351402665394188) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 9597689991) (lf 1007731) (lf 9002839851673342902292) (lf 9597689991)) (node (lf 57728185999369) (lf 963859940924637212) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581247) (lf 8264898035527627112476) (lf 1581247) (lf 1581247)) (node (lf 123709622493337) (lf 8265042165009354391606) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 96217938911367) (lf 3522847) (lf 135253218738246) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 1008900885470511148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57729259970569) (lf 6715389548831227346974) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967038111) (lf 12349300792) (lf 14967038111) (lf 14967038111))) (node (node (lf 100615582834823) (lf 3375433) (lf 8560262135479863541828) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 918844288233209928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707800064226900869260) (lf 7527082322370501181480) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577847527) (lf 6789149491433807593480) (lf 16577847527) (lf 16577847527))) (node (node (lf 8117414155484147122316) (lf 3187075) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101716973658265) (lf 7379472332187444281368) (lf 101716973658265) (lf 101716973658265)) (node (lf 134704470204565) (lf 9298167914032467279916) (lf 134704470204565) (lf 134704470204565)) (node (lf 130857723298000) (lf 9002947933666353479692) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 2751668233) (lf 15973728446) (lf 7305658333195195957270) (lf 2751668233)) (node (lf 128104447385737) (lf 810737553727979550) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 7527055294175667142684) (lf 1614019) (lf 1614019)) (node (lf 680011) (lf 7822338327135587500096) (lf 680011) (lf 680011))) (node (node (lf 1543675923) (lf 3506473) (lf 135255768875116) (lf 1543675923)) (node (lf 1433769) (lf 1008901984982138926) (lf 1433769) (lf 1433769)) (node (lf 119310502125705) (lf 9297942726354516951070) (lf 119310502125705) (lf 119310502125705)) (node (lf 106994141370981130044981282) (lf 16509788278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 31337759301653) (lf 3539279) (lf 9076897090125446414440) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 1135019269370642508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12322920488879004368910) (lf 7822338313941447966760) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7449976939) (lf 9002983960264349253640) (lf 7449976939) (lf 7449976939))) (node (node (lf 352291) (lf 783709902542848024) (lf 352291) (lf 352291)) (node (lf 417835) (lf 7084360455804573614104) (lf 417835) (lf 417835)) (node (lf 103367511405016791359471638) (lf 7822284274044454305838) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566549) (lf 114358739402766) (lf 8389566549) (lf 8389566549)))))) (node (node (node (node (node (lf 1138821) (lf 139104664576213) (lf 134149948997646) (lf 1138821)) (node (lf 1466531) (lf 819738699561877528) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 7084369463003828371480) (lf 1564861) (lf 1564861)) (node (lf 119311441748119) (lf 7822320302841473335342) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 92919001325701) (lf 794689) (lf 7674737329858134196246) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 878307491057238046) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 7379508363183486566428) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825608356753915930) (lf 8265096213702441074752) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 12013723795) (lf 3506477) (lf 9002758795676143108132) (lf 12013723795)) (node (lf 1581225) (lf 819754099167117364) (lf 1581225) (lf 1581225)) (node (lf 128107668906181) (lf 8264952079822667284510) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876131) (lf 1098979471933243419) (lf 1876131) (lf 1876131))) (node (node (lf 48932092846101) (lf 3490133) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015777091751) (lf 1135023665269669972) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 9298113868637915480104) (lf 6510223433) (lf 6510223433)) (node (lf 16040943787) (lf 7674485122781442850828) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1409359877) (lf 16577880247) (lf 7674737325460087685134) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 734173611149213724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 8265060162915189489688) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 7379562419573154644020) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7453250302387237781643) (lf 3358987) (lf 118758396592166) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 819747502097350696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412670170696942895236) (lf 9298023790048298139676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820749) (lf 9298122895628379537484) (lf 6241820749) (lf 6241820749))) (node (node (lf 99516339658901) (lf 3473719) (lf 7305793459875714990136) (lf 99516339658901)) (node (lf 31339638579221) (lf 864791188510081078) (lf 31339638579221) (lf 31339638579221)) (node (lf 13758980235) (lf 9298059819944828796958) (lf 13758980235) (lf 13758980235)) (node (lf 7852630117) (lf 7674485120582419595272) (lf 7852630117) (lf 7852630117))) (node (node (lf 119309428007049) (lf 3375457) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813353) (lf 7822122132363240767512) (lf 31339772813353) (lf 31339772813353)) (node (lf 16309199059) (lf 8264952087519248678956) (lf 16309199059) (lf 16309199059)) (node (lf 16980484325) (lf 114358605185036) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 13221666949) (lf 958553) (lf 129752305074196) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 864776894858919964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9298023808193998979228) (lf 7822131141761518780444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510288969) (lf 8265096207105371308084) (lf 6510288969) (lf 6510288969))) (node (node (lf 918828891447050372) (lf 3375389) (lf 118760409858116) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 864785697394393132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 6420223629252828135454) (lf 48933703852103) (lf 48933703852103)) (node (lf 1826911) (lf 675618011243266062) (lf 1826911) (lf 1826911))) (node (node (lf 30238650343447) (lf 3547567) (lf 9003056044246666379320) (lf 30238650343447)) (node (lf 134702322573461) (lf 963875884313002048) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724082829) (lf 6641611585233067819048) (lf 114912724082829) (lf 114912724082829)) (node (lf 9003074085041038983332) (lf 118756383326216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10478020865789331144716) (lf 3244397) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543145) (lf 6346436649659320827928) (lf 4362543145) (lf 4362543145)) (node (lf 102762974726248130400518164) (lf 7896107278036934131756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958063) (lf 7231952416195958210572) (lf 1958063) (lf 1958063)))) (node (node (node (lf 11208351879) (lf 139104664527069) (lf 7969885233938512265236) (lf 11208351879)) (node (lf 101716168335525) (lf 1008913529384468508) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564847) (lf 7084324429206577840156) (lf 1564847) (lf 1564847)) (node (lf 1008925627905638552) (lf 9298077847537477845046) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 95668115988614) (lf 3309861) (lf 134154378182736) (lf 95668115988614)) (node (lf 11745419407) (lf 810743601377476654) (lf 11745419407) (lf 11745419407)) (node (lf 99135754527527676485877828) (lf 7895981169550786134046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6510288977) (lf 13288128539) (lf 6510288977) (lf 6510288977))) (node (node (lf 100615985488007) (lf 3539273) (lf 8560226107782356140102) (lf 100615985488007)) (node (lf 1499191) (lf 1135017068199903304) (lf 1499191) (lf 1499191)) (node (lf 7449747531) (lf 7379517376979811090472) (lf 7449747531) (lf 7449747531)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 10551960982613777399822) (lf 3441021) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 833265998702641304) (lf 9297933715856727310360) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9003002017000365523092) (lf 7822230230848925761582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 81373390077966) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1138823) (lf 139104664461493) (lf 8560027918612425900046) (lf 1138823)) (node (lf 55528894341157) (lf 900803493190197272) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564851) (lf 9297978751853001097240) (lf 1564851) (lf 1564851)) (node (lf 119311441649815) (lf 7896125293534955274286) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 900803497552822404) (lf 3293443) (lf 101166076067876) (lf 900803497552822404)) (node (lf 7181033515) (lf 954849988058832926) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 9297969746852769595420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810587) (lf 9298167925027583557696) (lf 1810587) (lf 1810587))) (node (node (lf 29139004465171) (lf 3457327) (lf 8707745998485074772004) (lf 29139004465171)) (node (lf 3557187603) (lf 900818886352986164) (lf 3557187603) (lf 3557187603)) (node (lf 119311039013001) (lf 7527091324072197799966) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892515) (lf 1098987168514752539) (lf 1892515) (lf 1892515))) (node (node (lf 10330573028832560988180) (lf 3424599) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669479) (lf 1135024764781297750) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223437) (lf 6641611587432091074604) (lf 6510223437) (lf 6510223437)) (node (lf 68726792429613) (lf 6789068428839538032652) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 4630618117) (lf 1112522164304265398) (lf 8560262105793049591822) (lf 4630618117)) (node (lf 30239724216359) (lf 878294296783290396) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107757) (lf 9298113859841822457880) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 8265006135112823734324) (lf 5973401685) (lf 5973401685))) (node (node (lf 1946263557) (lf 3457297) (lf 135251071254566) (lf 1946263557)) (node (lf 11068532865973856010252) (lf 900812289283219496) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 98531217821732469624815622) (lf 8265042150715703230492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6241755165) (lf 9298167936022699835476) (lf 6241755165) (lf 6241755165))) (node (node (lf 117110136316053) (lf 3391803) (lf 8707746009480191049784) (lf 117110136316053)) (node (lf 31339638464533) (lf 1008913531129298998) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928551710789) (lf 9298077834343338311710) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517))) (node (node (lf 7969822186296669536392) (lf 3490145) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 6198817661073102192664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1744981) (lf 7527091331768779194412) (lf 1744981) (lf 1744981)) (node (lf 16980484269) (lf 130851279847436) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1543577607) (lf 7852466233) (lf 7969732111551181389844) (lf 1543577607)) (node (lf 57727112241189) (lf 900827138327379996) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 6346436651858344083484) (lf 4362592287) (lf 4362592287)) (node (lf 123709622509781) (lf 7379562420672666271798) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1171471) (lf 3490077) (lf 135253084520516) (lf 1171471)) (node (lf 34637770711055) (lf 900814488306475052) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933166964745) (lf 7527028273677414498334) (lf 48933166964745) (lf 48933166964745)) (node (lf 778327) (lf 936826796073680910) (lf 778327) (lf 778327))) (node (node (lf 84023517546404981246148614) (lf 3260741) (lf 7969885260326791331908) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1008911880586788928) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306155323589) (lf 7527055300772736909352) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927719) (lf 134149546344456) (lf 7449927719) (lf 7449927719))) (node (node (lf 85837127663780156267462668) (lf 3482023) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 7379454317788934766616) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510599237829) (lf 7896125292435443646508) (lf 121510599237829) (lf 121510599237829)) (node (lf 1958125) (lf 8560172032700990390284) (lf 1958125) (lf 1958125)))) (node (node (node (lf 13356032135) (lf 139104597278908) (lf 91269531746326) (lf 13356032135)) (node (lf 101716168335497) (lf 756694358199435294) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575609) (lf 7895981168451274506268) (lf 12953575609) (lf 12953575609)) (node (lf 778333) (lf 9298122883533751631926) (lf 778333) (lf 778333))) (node (node (lf 5435940873) (lf 3260711) (lf 134154915053656) (lf 5435940873)) (node (lf 131403384971431) (lf 864786796906020910) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125765) (lf 6715398556030482104350) (lf 119310502125765) (lf 119310502125765)) (node (lf 1013431976714764496) (lf 14496235547) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7895918115861830975622) (lf 3457357) (lf 8560262142076933308496) (lf 7895918115861830975622)) (node (lf 65424767508519) (lf 954875284275494988) (lf 65424767508519) (lf 65424767508519)) (node (lf 7449698375) (lf 7896071247040891846696) (lf 7449698375) (lf 7449698375)) (node (lf 13282128667113555558440) (lf 7674737322161552801800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 855771350710796430) (lf 734172511369134104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499763) (lf 7379481339386699038744) (lf 499763) (lf 499763)) (node (lf 65426915254343) (lf 7084369475098456277038) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 7969669057857863204878) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1204363) (lf 1135041812513980596) (lf 8560036925811680657422) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 954852741401444376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 7896071238244798824472) (lf 1466523) (lf 1466523)) (node (lf 135804653068487) (lf 9298113871936450363438) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 900812294652502148) (lf 3482023) (lf 127554355527716) (lf 900812294652502148)) (node (lf 11745452171) (lf 1008913529518686238) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 7896026204447548293148) (lf 125907840344261) (lf 125907840344261)) (node (lf 1728715) (lf 8265096218100487585864) (lf 1728715) (lf 1728715))) (node (node (lf 29139004465157) (lf 3391797) (lf 7674674288259443916838) (lf 29139004465157)) (node (lf 12282405043) (lf 963869287243235380) (lf 12282405043) (lf 12282405043)) (node (lf 7969930299079227113608) (lf 7527136360068471586846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851))) (node (node (lf 101715094462613) (lf 3211609) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 1135030264486920288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206733) (lf 7822203208151649861676) (lf 15101206733) (lf 15101206733)) (node (lf 13429720636300764741676) (lf 9002677717688710758412) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 9463472261) (lf 7986913337) (lf 90169885884436) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 783715955829489692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559197) (lf 6198817663272125448220) (lf 12953559197) (lf 12953559197)) (node (lf 5973401673) (lf 7896107282434980642868) (lf 5973401673) (lf 5973401673))) (node (node (lf 42334217805837) (lf 3277077) (lf 118759604551736) (lf 42334217805837)) (node (lf 95119232770189) (lf 1008913530189774888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 8265060165114212745244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980386013) (lf 882790748243132424) (lf 16980386013) (lf 16980386013))) (node (node (lf 117110136283269) (lf 3522875) (lf 7969885253729721565240) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 900825483422752832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 59928551661581) (lf 8265105202209998159902) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241477) (lf 82472499068936) (lf 15638241477) (lf 15638241477))) (node (node (lf 253979) (lf 3195235) (lf 253979) (lf 253979)) (node (lf 3825655833) (lf 6715326495137909162008) (lf 3825655833) (lf 3825655833)) (node (lf 48933972254741) (lf 7379562415175108132908) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 7969732107153134878732) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 2617434119) (lf 7047159865) (lf 7969822183543728963604) (lf 2617434119)) (node (lf 31338833158153) (lf 954852741669879836) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575607) (lf 7527028272577902870556) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509721) (lf 9298023804341949300790) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 3154239499) (lf 3440927) (lf 129755660517446) (lf 3154239499)) (node (lf 11142328850567594852390) (lf 954857684640227372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120437257) (lf 9297915704756752678942) (lf 44535120437257) (lf 44535120437257)) (node (lf 1843423) (lf 11140382747) (lf 1843423) (lf 1843423))) (node (node (lf 87421443301511) (lf 3211591) (lf 9076689904751377694788) (lf 87421443301511)) (node (lf 134702859460773) (lf 1135012667535679552) (lf 134702859460773) (lf 134702859460773)) (node (lf 130305886822541) (lf 9297942731852075089960) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 990878240020267148) (lf 3424633) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107875993) (lf 6641602569237720039448) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311307415701) (lf 8265096202707324796972) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941737) (lf 9002902897670079692812) (lf 1941737) (lf 1941737)))) (node (node (node (lf 2751537159) (lf 16510730462) (lf 118757322850326) (lf 2751537159)) (node (lf 15637749925) (lf 783715955963707422) (lf 15637749925) (lf 15637749925)) (node (lf 581699) (lf 6715398554930970476572) (lf 581699) (lf 581699)) (node (lf 778323) (lf 7896107289032050409536) (lf 778323) (lf 778323))) (node (node (lf 149538950201356) (lf 3408169) (lf 135255500439656) (lf 149538950201356)) (node (lf 12953444525) (lf 918829992434565166) (lf 12953444525) (lf 12953444525)) (node (lf 128107132035271) (lf 7822203200455068467230) (lf 128107132035271) (lf 128107132035271)) (node (lf 123709958062288) (lf 16375832692) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7896026205551422750854) (lf 3408207) (lf 9003056061838852423768) (lf 7896026205551422750854)) (node (lf 93696104730989123407855654) (lf 1008918479804039244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12322920481182422974478) (lf 7896107275837910876200) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449))) (node (node (lf 8191210140077751713934) (lf 878288798956634136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516147) (lf 8264925054926368129048) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151174) (lf 9297978763947629002798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679221) (lf 101164599672846) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1597587) (lf 1135041811574325428) (lf 9002839848374808018958) (lf 1597587)) (node (lf 99517413499013) (lf 1008889885857701912) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 7896107267041817853976) (lf 4362575925) (lf 4362575925)) (node (lf 8191327264458147414166) (lf 7084369478396991160372) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 11476770955) (lf 3178761) (lf 135250937036836) (lf 11476770955)) (node (lf 24741897609229) (lf 878296496611885096) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 7527136358968959959068) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321749) (lf 9298167929425630068808) (lf 6510321749) (lf 6510321749))) (node (node (lf 117108257235091) (lf 3522869) (lf 7674728331454972461094) (lf 117108257235091)) (node (lf 16308953267) (lf 1008913530995081268) (lf 16308953267) (lf 16308953267)) (node (lf 8560262142083443753096) (lf 9298023791147809767454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437))) (node (node (lf 119309428007063) (lf 3473755) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 6715317487938654404632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 7084360466799689891884) (lf 5839167571) (lf 5839167571)) (node (lf 15906726093) (lf 91268860657676) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 10000375941) (lf 7986815065) (lf 108861583835156) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 810733699330375708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16980091061) (lf 6715326497336932417564) (lf 16980091061) (lf 16980091061)) (node (lf 6510288981) (lf 7896125296833490157620) (lf 6510288981) (lf 6510288981))) (node (node (lf 112710479093893) (lf 3408153) (lf 134152767569976) (lf 112710479093893)) (node (lf 15906218149) (lf 783720904101576748) (lf 15906218149) (lf 15906218149)) (node (lf 44535120453701) (lf 8265105201110486532124) (lf 44535120453701) (lf 44535120453701)) (node (lf 14832803997) (lf 666609718919331852) (lf 14832803997) (lf 14832803997))) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 8707800052675719594040) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 918841539252813888) (lf 101716973740181) (lf 101716973740181)) (node (lf 100344827939109294114947084) (lf 7822194198753371848744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676901) (lf 101164197019656) (lf 15906676901) (lf 15906676901))) (node (node (lf 1302683) (lf 3211625) (lf 1302683) (lf 1302683)) (node (lf 31339638497305) (lf 7822131139562495524888) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762089264516544363790356) (lf 8265006130714777223212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958123) (lf 7674593209172499939340) (lf 1958123) (lf 1958123)))) (node (node (node (lf 10134560903) (lf 2072701) (lf 7305793440084505690132) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 963856087936163868) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819292335) (lf 9297915703657241051164) (lf 12819292335) (lf 12819292335)) (node (lf 119311307448473) (lf 9298059833138968330294) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 783713206178758790) (lf 3178789) (lf 118761215164496) (lf 783713206178758790)) (node (lf 11745452199) (lf 1008900880973979692) (lf 11745452199) (lf 11745452199)) (node (lf 57730333810761) (lf 7084324430306089467934) (lf 57730333810761) (lf 57730333810761)) (node (lf 1826975) (lf 12349038648) (lf 1826975) (lf 1826975))) (node (node (lf 118207768879239) (lf 3408201) (lf 9002983993249698086980) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 954873077803057219) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854109071898132620) (lf 7822230227550390878248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 7527046284777389129752) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406084) (lf 6715425586424339398702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 9002983962463372509196) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4899151881) (lf 135255903944894) (lf 7674593214670058078230) (lf 4899151881)) (node (lf 12416524425) (lf 819744752982736926) (lf 12416524425) (lf 12416524425)) (node (lf 1630403) (lf 7895990175650529263644) (lf 1630403) (lf 1630403)) (node (lf 1007699) (lf 7896125303430559924288) (lf 1007699) (lf 1007699))) (node (node (lf 82814444134824463330082835) (lf 3375405) (lf 135255903092846) (lf 82814444134824463330082835)) (node (lf 1581231) (lf 1008901980485607470) (lf 1581231) (lf 1581231)) (node (lf 128106595147913) (lf 7084360459103108497438) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892581) (lf 747687706351681572) (lf 1892581) (lf 1892581))) (node (node (lf 31337759301641) (lf 3375445) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730988573316399126) (lf 963886874261880899) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1712209) (lf 7896125290236420390952) (lf 1712209) (lf 1712209)) (node (lf 16040960235) (lf 9003056017858387312648) (lf 16040960235) (lf 16040960235))) (node (node (lf 417827) (lf 878297595049787416) (lf 417827) (lf 417827)) (node (lf 417819) (lf 7379508360984463310872) (lf 417819) (lf 417819)) (node (lf 103367511432038939215052822) (lf 7896071250339426730030) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566517) (lf 118756785979406) (lf 8389566517) (lf 8389566517)))))))
set_option maxRecDepth 524288 in
private def p42541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97484752af9e923cfc12c8f3aa55b3cbc7a783331e754aae100804104454aa61e583c717f94a9e0808138903f1acc32d86f09033207c3818818a54b005c05d91a2a5471bcc28786f4a5431adc2cc86f4a53f101c43e529d8b261ad42b1529b93d224164e78904a5331ffc4018e88a52f0a2c16d52958e8a08aa949c09d01854a463f28816a51f1f943a08816a51b0e2c1c2841aa517117c1cb5289820205ba943c58f18254a1622d8472a50702d465b49c39272270a109c1f9005a0a941095281820204fa93fc09d01c549f604e80dea4f7027406351b9837e46e434d42478eca091a37cc0e30526027416346f78df21a2437b4937880a251c49b492593b2249293cc47d0e8212a435f85dd230149de35f918083b706f40ed52758db21bc2939c09d018949c60e181bd018949be2d387f0a4db0274070526b840a0a4c010436f86de08da8a5c0130e3545168a5884d109645128a5d14b10ae45ea934c47700b612ba912c317083520de0ce9224906b20dc41a9140a4cf080c3b0871aa4cb042430385aca4c70174148526193be22824eec8eb137925564aa89dd113d497e3fe9006930727644c1525d88fa142401e84a693af0edc1e48e4e912b22544eb525b88ea123a7c8c02d006a3e4292cc9dd12a9495e0fc8212a4ab017c047525388ea1c8c26a848e8fcf1f9c34d5251865e1c94018821485230a4405180dea49f2044437524d820204ea925c46903e5492629186a10a75491e0ad86dd03ed033636f846910f903260648007019949162c780f6a33711848cd52438db620b443d5241836e114c0a381e4a47f06dc22a80d903cd48f640688070e3507ce0df81f28a871b5c91d453d8a7a19cc2a1523b88ba21f291cc6d1036e05240f192378bf648a68f088d684f31b04438414390de21c43f2873b0e3504f609e80090285025e100803b0e860d4413c8228812b025c0028094a44b017c04a5219808e128a446c01700221b74070488b8006223444551f78f0a14aa460c0a10a8e031a25ac06d096912ee4ec88c0896b11fc30d8763097509b6233887e80f31cdc250404d809e0144029804d009601e47fd907321460b9c101922f21aa09b43b290dd108242cc134838d047d09b691790d50406489412390b3072a210486e40e78e4a084a03cc04f00a20134025847f00f23b4c7f5906f05ce1d9c07384bb23ee1b7423081f280f303c4028804d009601e47fe90a505ce1d9c91791f7244a43841ca90b5108243a203cc07700ea01e4028804d009612d43b39219244a09b491c922f24524002136c767244a4864173826d24533ffc42b8ff6a44b080c91b521988fe4862136c2030ece0b9c80084f704da48949145239a3ee1d9c23f80e702d612ea91bc269071a0912912d225048948d62318878a467176433352318c1a12e2917c2030eb609b412142ed81460bb406f522d863e106a915c6bb0abd48a623f84f70eb212e2913c047027d48960b08bce896b012c25a9225214d12d623f84b4a44b012c90e90a908fe489c25d87632449489e025921d2152186c912c83f215d488e2d2869aa4431d1402484a492a326944a848e193be238290fc7e5105d12d630784f50969487627b921b8eb2484a90cc60f09ea12e2474c1030835224e0228359027d0b9644988e8814f070c05342df85ca0b7c20d5217814a038290ac47f0969484e23f84b6a41711fc90551ff8d621a946ee48d3a3fe234a908c575241f225c46c520d848e1d843b2887ea4171d9c25b52098406091a903c10702d94816080816ca407164c378518b8d72462a900c44103b125d64ba91ff93da269a8fec13302460082096c11f025a00820ecc6bf03b147ee35d85e0a3f311fc25d51dd837a47728fbc2030ece091a8fac5a50bcd476e0de91da93a727b44ba48b7939a22da4e3c9d3138d47ce35b86b9197147c63f28814923f1eb43d88ddc9137226c48f51ef8d6e47b621f8870a3d7277c4a551e98ece09128f3c9c713a625328f2c9a7131727b44c5497b919226a244bc89712f524064f28900a3c7477c30049939362264a8f0c895131d477e4c989b11251473e0de91cea3bb1b0c8edc43703b547664a889a511cd475e3608560932f252c4ef8996a31b1b0c8c651d59232276446551cf8d8a473a8e9c94b13be26fa8e8c1bf038603828e7c44503b5473648c89d913cd472e8e5884b109a42da8e5d0b9109e43aa8e4d0bf21de215c87a51c78782082c84751c5817e076a8e1c205040e106a8e0c44b233946fe06791bd912e22bc07b51bb927a23264f288c89163250c07b8899913222c28dcc10903e546de19c893d122f279448b51b58902120c34d51b3861a0ce28d8c62f0b3e17028d7c42f0d62461a8d6c59f0bf546ae18b91a9852210ec20d51a7836a1ac40e551a5887a049c8c0489d913a262c2fd51a383b6075c21e813ea34311342258df0a33f0b6c1fe8378a33b0c341bc519b837e05640f951998e82129a4dac8df11d7277447540e581ca003c073494591362512489c89b1225222644489b50df9243e4e7890e921327b44845197820200820fac1bf03e946562d285e293c727944f15193927646464f688d291b726c446d518f8dfa26f44ee89b4a31b06f4060918b8882076a8c4c899119d461e0da80b1039a461607b91839192279445541d9837a04a40ec5181837a07628bfc5250ab1) (q (ReplayFast.packedGroup 6 0x1c8c3b752cda5ae4bc2965c53324a5492684a8857212d483636c81f4a3971ae421e81daa3931ae40eb51c585d247063b08242a3471d9c25c51878eb212e24f6d1b526890916134824493cb06f48d149d9885a461a247c475091d2746101920c939f472c8e449bb88fa4db24dcc03726c926c602e9364935f069496d49a588fa4b324d1c05b265120d6419883481cf07e4073499f8b0649220e5c1b5039507860db81e083cf06dc0f3499d8d864712432c85b10c9085e0fc8216842307e4108421583f208520e6c1b50399073e0da81ce838f06d40e341c9836a0722245c4750915123623a848c892711d4249499b874a47020f4c1b703d107960db81e483c706dc0f1423983f608e2257c477095d08d60fd8234928f136496540ff928e03fa495c947125523764a388dc91a3251c46848c5928e2312459c9471165261e4d889ae92e326c44c34965936225c249cc9b112c9224649c8890914b24e44524003934a000a4acc9a512b125be4e7896e92c7273c4b148fb939e23ea457c9cf115d25864ec89609233276448c48f993b223e2497c9e5125d223e4f2888e92d727944b5493193da24c204dc9ed013524864f689208fc727443f146fd93761bf24ccc9b90df91a1e4d18686926b26743434933933e1a1a498c9990d0d24be4cd8686880b24d420248b592621012453c9330809223e497840481ff22d407f409b914e026a001c88f000522464488002a63706f498d53738ebe12ca95dc64f25754bc602d92f0873f11fc1cf436588fe0d9294ac2012529084e3958212a4cb120c93253718dae4a7a7c8c0311f21491e0df9246a3ef12048fb536f8da648fa928c25924a1486623e921880f311f403c42ed80ce0bb28c5c1bd231547ce35a91f282170704085429b840a0a6a121c2030485090610182408a57120429541d5837a07520ebc1bd03ad07760de81dc845708041154229840208a2112c2010449089e1008226847f080c11f44a388fa128a254c47d095112e623f84b88643081c19045ad890616b2111c201044507c60df81f083ef06fc0fb41ef837e07ba252c47d0949128623e84a0a6731d8c99c5301840a4c02986c0672619490e2319242a44311f4910536d8aa212929b5c15100414da635f813ea6cf13cc909536584fe02329aec06323f12686343840526ba2682965c03325954d8e09c801701854d86031935f8ebe484a905c4fd00c6482a983c73d260d46ae22f91aa919f233c202935d936224d29adc323027d23ce49c88f2a633094c98c53598d1618721c0c3810835123e01780b5091d4d4602e9350a6a7017c9a949dd93ba1dba9abc03d0a124b129aac173002e038a9a9c173001202329a8c08d269f001c071534d84060e3c3b28240848b080c122824307020b7a952c6c325494ade3b192b6a69726a44c0c9e513014b2e23a872325954d2613491e8a68f46ec236533f88ee4cfa9a2c7e70d3604242d6449188ea124211bc1fb046d4c660fd874d26314c063c19300a68710fc20d4395819a0392123c06b04060e5412351e9840647a29a0c027030a020a99fc5f1095d263e343898f13b226728f4c38d23d14cf6050869a938722944e1876ea677252c041533183424cc2309c6170c254afe03692be8b9b173434d533988fe01b430d84b89177015c45d49df8eb212de23f8063096d27164ef89c4a57b069c95e53378e5214dc9895335802e03a2999c1a3266300e4049532f8baa19a2977c73725dd4cb636b86f4a5df175c977492d93da24b4202532b85c6106a994c36d25e14c9e0d193258072023a991c47f0eb213fc25b5321840647a298fc195012517a601c808c8bcb179434585e8a63b1b6437a44a788fa129a98dc6bf03ad1d462858750a6330db411b530788fa010c983531786a6176440d531586960cfc20d53138efa1e5a1c5c38507164b7a988c7ed08354c3e3e980cc829f03f40a752bf8eb211fc27d92bea61b0b9c917530b8706106a984c2c901c54b5e96b8958a60f155c25253058aaa152434d46138c261a6a918c47f0eae13ec91853038db621f2980c2e1056a028c14d52ff832e0f9a97ec7e908354bee34986f4936f277c4db86fca5f3080c12247518e6e1dea1b7c1fb00a21d441b752f788ea00ac24852ef88fa4bba97ac8c911a9498614c841a929749844a552f380561892977c04725dd4bc60fd8753046d4bbe28384a6a5db069c04a52eb834e4ba613f8094a5cf11a4972c6df03e54b8e00280150e82175425352e18bae04ea96fc2c10566106a96ed1eb12ad4b6e2ec8353027d4b66417875d0a854b5e4d288f08c170b0c2ab80c68c0f182c303869aa5ab1c4440a462588ea1cb42da84908c47188c3488624a5a701bc90552d18ca64b3e2d28620a59b1f943a0871aa59716dc248525d8e82175492e519988fa4662964c9c1258f020c451c9a511454b160ce805f01250e7e3b1806309710e761ce840f073d4b0e01b927aa5831cd43bd525183f2494295fc60f09712736004800502d923be002816e896711fc25948bb83f603f40be836d046e053c47789cd11754af6142851301290d9603484b686c30d942048360a5771acc36a86f0a3d301bc8f452b982521afc2f152b78c1a12ca95ac425083e10846d452b38d124ac6231887a82eb00dc046800f018d05c60ba801102e14abe95792b1212e095c85c52b184b6) (ReplayFast.packedGroup 6 0x549648c8336aa471b6c91d5521884e082c1e0833aaa3f049c0ea551d8e7e089a489c2db122615e2a8dc1052a331fac2d65517871a01ac9025515886611caa89c6b90a8654463ea932caa1f24b447f82a8aa1b542416d550b8e7e0892a84c8db1221541e11782d4a39b473419b5505816a14faa81c5970d6a4cb2a3fc6b328fd49de21b9276aa030ff419b54ff886e11caa7ec9072312073aa7dc90905b553e622e8472a9ef1d0c39f8872a9eb10e44b8c7ad04f11a0619c8915123a24b44b886810b8153ce3c986ad10c953c62228870a9df11140ec54ed8f1621c2a75c2ad067253a648c8902a9cf0fdc19b54e587ee0ce2a71c5230a7d53862cf862f0bf5537e36a86f4a9bb208c1bc400380062662a6dc8831a4d5366413882b0f561e8438d549f8886527aa6bc21906b55356349855ea9a71cf425354d18672533e44d898881731ae48c59181007e02e408e8020a99b069437954cb910239eaa64c4530da2053441181e906f2531e49288d6a98b195c37b54c38e821292a60c761048152fe4e98578a9031b5ca4049db92e2276aa5ec6d70de152ee2d4810aa9731b5c37954b791a22622a5ac435239e1b141618870a967049c1af54b184320d72a57c5a50c3d52b61178376a95704348c054a98daa195c37954a78a4615e2a52c12f06bd528e3fe87ff1c6952864878926a93f1adca4ec7af10e1526e9078578a9331b648cd54978ec612caa4ac1110395524e2d285dea92304d48c0548f930616f22e5c5cb0d35523625685fea9171ae49c4548982960de2a43c30d125951fe36a947ea90b51e429d54838232073aa40c6b30de551fe32786f2a8fb1d6c1204913922625f2a3dd46f031551e64b788cca8ef1d8c25b54758e860892a39c52b0d3551c64f4896f0a7d51be46488bea8db0114111546b912e15d2a34c7390449519e35c91daa8cb089411186ff000a090aa31c6b903b551860369214a8bf115c1ea8472a48b02d406881e7248a517645788d8a0fb013c028805320f9516e02884cf0ea6020c4aa84aea513065494454598e72515e01d822683a700fc0a081bd03a61a6a8cbc065232d51563a98234a687206c40a83172685514e0818320a85350a420d42f380ce0bca449c5d911254cd6032933502ed51460268082a89f1d3402893c3046e0c3422888a785b6243c453544d80d249faa25c03f018d512623486df10f5511e034935e8c4b4cec31253958b764e528e0c0672381511619182148aab010c2aa84a4a887009c26d93e6a8830104113543f89de129aa0fc745283d50f68ef85fa84f7011413d535b8e624d6aa1dc6dd03e950e63f48320a86f01143a18359045150d64c685f6a867010c25154318e8a0124254542f814247daa16c29b083550ae15894298f0e0a6aa13c02b0105509638887011035508e080834f027d508613983510451507e02484a68c1315142a686038c12180c34d48e591ca0852a0ec9bf25b5506e2eb92188a071cdc28189baa6eb011c9ba49bb808626eaa0cc53f12de24ca13dc27b0e72505e1a78228a8270cc4a09521b80da486aa0ac73124b513de3ac84f6a8271cbc10a54118a4a1e22a07c3170735503603286f891cb239408d540b8e9e08d2a04c39d06da359aa03c6b710e113de27b836489f71d6427d877aa80b500c12286ff0452089c19e82b105be106c1c3823ea8070aec1a482228ecf1d9c12154018562106a9ffc061012549560ce9254a7cb4f9492d53fd80ba027498453fb80660cbc10a53f98a2600ec13e92c4a7ef015c1b68236a7eb17049f9c98312694fc63a18228a7df1a2431053ed8e72089a9f5c6910de14fa601a873127ce0cbc4a982e504294f9e2db8490a7cb47ac4df876ea7c71cc492b91d909214f863a28228a7bf00f42828090a7bb1d1411353db857a089a9ecc05f033602329ebc03b04454f5647083ab04294f4e030826b01194f464708214a79f018c27f8090a79b018c99148e5916e23929e5c03d0a1602429e4c127087a4f1e3619180a58700d4392876f137e47ac470925b24ae14b414e92c2a78b0bac93f535b806a124410a85af26b54f0e3a6825504694e6649183788ac7014412a93408abb15743468562a67f23ac98492f1002e4e62246c03309194c263a9805b11d64c2411a42f385e61d8490451c185e64702929d3452595174e4df91eb0b0a494a2e6c5d30b99016602c933ea7831f94434881685730ae49dfc783275d4ef648288a6a7770c5c1ad53b9863e49ba9dbc2990e354ed62ee84a8a7671e1c9d7c09f05354e2e3619388a70b3fcc849856b270a4e2c27f9090a7174e2c9d753b18a62494a9d7d3af270a425427e9090a75f214484b448d8b6e12329d6c46308354eae35b886a87070e0c0b9531980ae4c629d4c44103b94e9e01b808ca74b116423953a38ebe47e29d0c6b30bc14e7e92c89bd25b54e76234939b8dbe07d29ccc36702e54e5e0c39094a59700bc96553958e5a12429c9c28301294e460a584aea71f1d5c3bd538d88ca07ba9c5c56b21254e2621b9180a70f116c0f75377a6ee42429c2cff326da424c2b59090a7071b0c0eb52dda5ba12ba9c0c5e126ff1a5c2ad537d84d601848e2537b91ba1a1a9bcc6d903e14dde84a85f120d94dd62ee9198a6db018c90a40a78a4e029a9b2cff301da3e729a2d1d325b54ca696d8723006626fc8f58490a5b7))) (q (ReplayFast.packedGroup 6 0x54aaabac5a52ae952ce2c19596a9631b44ad754958d8255fa9f3c43d29654f8e214949490bb10eca58456389ca158a3f1c03527c5182e01993e68707041c1c141b98086182a07fc1b901fd06ee42e87e2813706ec04d55ab885a56aab0ec4312c39505601a9414a8ab016ca2a55ad8e8656b2b23c43929f14bce26d92f2a72b00cc9ca5517832e545a944c05f251153ce21794f2a9231afca4856458d6e52e2a01c27328054ade23f92b6ac87116c9065145a28a20cc420883f228526760de899cac8310dc0ec42c58e7e0b12a1cc34728714ed63a093b4a7bb01249ee54078872501aa2cc27d28b1468e03791a2a52b012494a563f8dbe0334a24919b0eba20bab1ec45b2b055406a8082a6ab571abcad5563b8d5e4d1cad556398db21974379563783b656740635635a302076c04e91fcac671aa40898431039558c621f812f10220d7ab17c23b25154ac636b92b0ac5b1ad42cb86eeac571084236557789421b0cabb56298d5655cab0dc6af2c3502e622080b8a46f48dc0f2562783ce517407c56258da205240f256238a461a9c343561f82b211841cb561d8d620732b0cc46908ba119c6fc8d152c3239e49b788d51192587c34e86b90d6a1adcb0e561f88ba11a468a84671bf24dbc46c88af2c3239e436b80d1080e1bd42bf95031ce603dc05480b303b63272b0cd61f08d2117468a844908ce37e406886cd03ce236445786e1080e0394b0c858b2c42166c7fe56218d86076ab0fc46908ba345422484671bf2034436681e711aa23243708407193a55f46db80e50b163ff42cd87b104f2532a3dac7b504f1587673d8c9d1ce610c4b0dc0b3039958660548e790b1603dab0bc4670f8e21e2b0ac6d310f621dc22487b92936079ab09c3fd089611b41b482d4ac2311a40f752dd807609d49a042c580820b14115440180561c8c3a584010106228444f91eb24b2124431795c888031d2c01587230c8a18ec96e849086fb3fac25a900886f70df41fb837a87ff10041ff893287e70fd41f98932ab0f1b3c2cf95870bf150e60819438a78701449e1535ba3d623849ad53b5808e4ed2b07c50b13bd583601a87310921582e02f8101032a05ca96bc05925ae4fdab04c64b0c9218ec74d502fa062211481756079d8603ac764560586660852ae7c73d2b9d580e8f595faac03001490949dd93ba08d2affc0350e62495a8a5c01522954b1e9fd8183258e239a9fdc73127f557f608a8214abf71c8c92d55c389da570aafac0412be94b8602392e0abf320b41d055f7832a0232afac73f058a089a3a8c7570ea157ce2798090abb307040e195d8a6830afca8e494b92964d02a10c7432841571e2ee95c691cb1cbc19988e4abe328dc0588abeab9b1d04ae655ef8baa206aaf6c699037a1a3c0e180c90186010c2ac51d185ce4742af5c74f09aa093c92955d38382070cae955e9871a08faaf3c6610cae12ca074c00501d1579638f82550edd47460e181bf00ce03a2776d5e50fb23bb4759805d23a13bb677680f11d8557963ec8eed1d9203b4761476780de1d9aaf1c93d08d9578623695df920a2502970c1c1037a4b82aeec92d134d576e0c085f128b5576638287070041575e0598d3cabab13cca2355d3840200ec01055cd8a025732ab2c0452ac95746006871aab9f14042a795cd8baa1282ae5c7110f6d572602984aeab8f0d640a055c588fa11fc28d55c38e7a153c25255c184a2062404155bf953a02c451655bd8e121edaa28d451042556ee63480b31b8556e627a935eab6f26d4109545191ce228ca28414f8bd60d9c027817b029d56d63ad8242ab671a54ad8c41310f92b4e0598ad2ab5f05240f1524f8d7a10fc92755ad86a20892ad5c0b7039956a63cf87a90e3551e62c186a1016e0734a3c9596ab4f1cf439d85deab4b249449f55a38f0a1a6aad0c6bf014a1a6aacfc6a5292956768e7803f2a9505960b281690041566e2d286510bc155961ac9564ab3311f42408558ab2f1a84a7155958f4e1e7438d55939012203c38d518f80fa03ea3c8c7910f1a463aac8c4610dba05ac0f9558f8e161bfc40d558da39e1b142229181007e12a493c87a710e5562e230815903dd562636e815b03e1561e2ba9585912e2642ac1c6dd02b607caac0c46102ce07baabfc7ad0ac155f63529572aaf703dc4d9c8b3136555e604080faaaef1d049ba84a7017e0772157c6970d261882155c2af07e20aaaabac6532aa955ce21680b1039955c68ad8f77098a459a8c7d18f0edd55be2cf86310b8155b6a17869aa8e31ab4a3894f2aa971b14aa5556b88425582ab4c6c5088a21baab3c9192a4153c636294f0aacb1d0c115554f8d8a553aab1c1292635547e21e951eaac30a2c15654ed887e53b2aafc59f126155763e39552aab71ae437a55598d724cb2aabc0210e2a14aaa95c82d2a5538861de83b11c41555609485e0aaa7119c43e55518d724692aa7c1272a95553635b932caa9711148c04553888a473c2a98278aa9304348e4554792de2362aa2c30d2a87034ca6446f18daa195c37855418ffe200c74c553f88ba54baa9ec30d07560344a6454e9a9d20a9aa9dc743044d54e63b28240aa6f04742d5810aaa6b10e4a2f5533886e517aa98c43910e1533635c84372302117436b94cd08e554be21983db08e554b6033823eaa5705841cd55298cba5202a93c65d0ded) (q (ReplayFast.packedGroup 6 0xed4b85524785f211a436f8e55060635c41da8b4f1c0208bc06687bf0f860bcc3e987cf0faa512488c9247108a1f9488d570faad65c3648288ccae1703947fb570981ca5a6c7fb5707ae02547ab82d65119315aaea5683fd05a95a5e64c961b1cc9491e4179247087620bcb55865904425a5ab81c82f2d56491ab80c1f5013a5a62b54c4690dbe5bd4b5480ccad675acc732858501ed5aa63e187bf087611a436f81bf03ea5a64b54809d2dff10ec3d58221058d0ade21d8463062e06f409393e708360d6c10c8221056e077435f88150e16209c1cc839b2dfb01ac12156fb8dbe466ab7ccec9053a10ec96f841b1f020ad4158900306b657b47f9877d0e5600b410b88e3138e1e5c2968537276a3fe2b7bc41b2deb07d40519698ade720541af56f19212231a090c12102620082b30cd2d0da65982b5dcd110da65aeab77c81506c15aee68896bb03cd5bb634481dcadd734cc7358c2d0da64902b74c3c907623032b73cfa125263fdaa9dc43d27ce049c0ee835b017e54eab72c4950ab90df624b881306f95b8e5f296e187923e82b30d6611a595b7eb308ce897031654b0b882710561f1caa986930d12119c3ee85592b321dd424a841917021f24b3756dd878e0f245e9566b8d5a1e4cb3556db889a113c67d56d982ca07cab6bc3c917ed5b56293969893a3091c4e896d380ce5842b65c9d100ce4e6a179c2f313a201ac0fb56c98296063a20cc415081610649db56c5986205345e155ed882a102c1ae550d81b600823f8cc0d1cda0524688431b86361fc2a48cadd15c21c6a4b9c31900410df6333935c869b59a41be888312e60d346df8e0112ca3a042ca80cd1a3a11544ed83090fae0f3c1ee827f1caa3064b31949111aa5b2c65249db8fba1de4184434d9c0236fc14587b901aa53ec68e8469037e1f0c3df89651d0216545a989db0f521dd424b855d06124ecc13995ed069a593aa7dd36f08aa54324edcdbf1c020a2c5a78b530dbe11a4a2496c92cde329472a965108a253ec4634965851610bc3568793016a592c483896529c50dce16a837303c125ce6df8b4f16a61f1c17e89db0f161f643eb9553019a585c34486c70db6347406989731d021e7c3d496c52cde329472a965108a65b4446349738d5a25ca4edc7c71b7e0e8cb698e810b2a1f1caa996170fba1a2434986db10421da42ac8e8b090a125474387fd0d5218bc2cf885913b616f2b69c6ad0f2625ce05a80cd1a3a1614a7180d312e622cc07b56d1a322079aa48c1bd087a1b0ca4881db0a96155c28c851f0c06199ab67c43d29224a94b4c56cd8d860772b65c8c92ca15b2621e86c3238646d438d831b0fd6106cb5b869aad8f02a40ee56c5887a4f24a4881db0aae0fa4333882b26b959be415966ead87048401049439132250ab5bc5250a4e0a6aaf6d1c32d6e106a34cc68f0d3257b42af56c188ce20ac41393b6ad7f4384849824f21495af67fa8ff3049e4002a25d1812896076a9dbd1c3276e106ab5dc0d31a215ae6227844b1a215ade1a0833d0636593c38d53ed80824fb2b5ac0cf27365a6ab59c0d51be95ab622696acacc3113cb3056b183b6460401f927a90c71f1c066437d91060df43d88e810f9e0afc3ec87d705f20c0c06688631ae150367cf951f01663292431cd1d1c02034422a80e50b0a1b4c816962704b6424a1bec88305f23804b58940d1a3a4dbc46c88af2d66235c44a88d501ca03541818d710fba1da43b8837d08c6395412085ed845e3fd21becd1d0da606dc1d1887d10f21b6c4108e8b10b6400c8028ffd10c6159c2b48861125e3fec42c85ed06f95ace70080d5060635c42bf859501ee03e474080a9016601f4652951f18315ac617c8e0101aa0c0c6b8843b0f72503468e80e508aa4dbc46c890f05b60b74144822f1caa0c5c2318ec908355abe7f9900104b6093c78f96831fe95ab62258df4ad57452c38d801b01c55aa636f846903ea5a648e1801b01461c6cb53c31b08355a968009009107e3ffab51ccbb2c363a82b50c7030dfe20bab4fc9c711c5503617c843b037e1b7c234968f03e650340fa569d8836470c14a871aad3703540698cfaad3307cc0fa806501c55a5e37c969100d21472b4ac52301aa16143678578ad27464c236569180ba1be2b47c43b067a5002b46c04309515a2e00b8172ad131fac38d568780ba5842b42c8c513294d7628f935d0a295a0e030823ead030ff416b567f892a1562b3ec0a3053559ee06986d303cd59e624a865f0bc959de3dc96758dbe11a443f5673826a0772b38c33d058d59be413871aacdb03542c280f8ac6b1afcb1a566b816a538e2c294e2ac971e4cb2556699c9a599e4418e2e936b08544da8236aaab197caaa56658da2079ab31c0d1028e07823e4c7c92821598606981e6acbf24ec236565d8f720332b2dc461083553760a294dca7b701049ed565981aa0b6ab2bc49522fd595621e9490aca7053436881e4aca31ac4ab9564f892e1d1ab26c415058d592e05a82ac8a7f0ab429f964992ca241ab1fc2db2c0b242449d55e5824e10f40ee47c5887a46023e0c7c10f8a1c6a922c455248950161339404ab8358f4b1f44018986100296bc75325ad56be3a695e4ab4306f4ad055578902555aa3cc42d28f1565e02895c0a8a300b4a28525389aa494a952c007254955de3a09576aaff1cbcb02552b88c6) (ReplayFast.packedGroup 6 0x38405880d31f012e06b0b882b104e218c5c98b971986377469d80b1089e59ec06988d511b2232445795ab2c5203dc75485892b522e0474f566191065a5cb8182f907461f1c43195532d721a24b98893b127a4644464896b2d765b7cb9d8421087e25c492788712d4659843c580b50d4e538ab81d69707ba0c24441969707ba10ecb5683a32e821ebc4b8886d06a25c0cba28c5d19323204b8e822f01ca5abeb57947d1fe95d16211846d127624f48c888c92c365982ba1c411058d5c0e21d87af10e21a3c4368469019a5c0c8e187bf0f862cbcac95741ad5a39c46618e1d2e06108c69d846d12765c568c8936ead674dbc69d5631ad2e0c5cb599715087e58c4a95973d01ca5a6cb84830910a621548008fff0ef2198ab9fc0e52d3659840598f80ae7b118c0df8159019a106cb0897358f7e59f2b8ad6b311065a5c18b8cc31c3a3774a958423089a02c475896fb1a760344b3286d111aa23648c888c9115e24ecab981c701e611b4338810d00e620f442a9237028a06a2b59d697062e10ecb8a87af10e221b41818809101e5acc34786890876118c959887d23861efcb379709078e2adab8ac43b11065a5c18b8cc31c3a54ac211844d1d625c5469d9665232224ec23683c72e695ace0df81592c3e118420d839b0eca0a548a58242ad2f220cb59973d1ce2326421f84230f8e03344b896b92d2e4bd4b5d573dad66220c17c973b087e25c4431844b07620324b988fa112764644b6f80b52cc15cee2258ddd10c60ec4b158d3b2e7324ecb9bd1912cf55ace44197371ce2326421f897108465a5c73288cd016622bcb59573787625ab444197372e5f5c24b9880cd0f72581421f924f12e25cbab98c46d2c56108c638572f927624f448488c92e623204b978c70ae63108cb51961b2c523742b02cddd2e625814b15573791065c24b81c43b2d5a06fc23480cd2892470c3df87c310425cdc3d7886d1012203cb8157379986387421180d508da24ec2b3973586063632b99c4232c355cc670e8ddd2e5f0a2cb2c572d9b1a08bc70e572b8d16187ab38c4690dbe5c1a148c43b24fa0a44b38841aae53067c0f95727889e59eab6fcce90da65b7ab34d669197d5c666a18c5d2e3235e2b92c58913b15c8e1038972ae4314dc89454d58d1253529b5c29508350dce0db919112120dcc496415782ae4daab8fc05d01215b3606096ccae3b312c0688c80ae372084a2457198b1246bab82c469019e4e6ab7cc43b08360d6c10f926aaddb16248ded1bd11b15b9e07b96ab9132241ab48cb4d095a19f43005669aca23762a9dcce92ca2312aa86cd9b2ca23202923d7051b652d362c484ad0ae9159e4908909045e0eb4b55437f836606b402f809086fb194c2d292b8862b02043b68264859b0ff4166837685e74f24740423185aa0ff41bf41af81ba543204dc883069a59a40d78c19046236fc04d82f31a3a0c5c06986d3062a2354464896b13025944b358ca51d021b0cb2a87c51d0e043435487fd2ade490c745431588c6078ca5881451d1620b41cd42f390c636fc70089651d020bcc3e187bf0b2a2d3c5a99591289259bc18487d30f9e08741be964e85e736fc70089651d021b7c0df84632cea5b3c70080d5194a1ac405889d903e65c047d78569096a3e9204dc8832cd20d340d782311b7e026c18a87c71caa34742298c19028e034c17981e111aa23244b596512cd63294740843d0d8616540ed926d00d2019483990750ad241e218acd1d1c02034407282f281371b7caae8dbf1c02259474084690dbe06fc5a68b511caa026cb678ca4846308c417c8e01062a347406880e5062e10ec60c8ff7079635c43bc821910ba40041ad885710823ffc804882d24650c5618b8463087606fc20d86df05f25bd2118c2f9183238041188d1d01a20bcc18183139c0239546b8952d07665c42179cc191caa0edc7fb42318606395460c83b71c02035423486df087635c4117807d019a0bcc8098f5d0f9e5a4402e821f011906be4418b53069a59a492381af062e54ac74582310f8e0bf46b896fb1a3a1b4413680d3062509b618b81bd087a049c9f3835b0e865b04113826d00825bb2189cd1d1b7e10bc65280b12ca2231c4669191115e24140f381e301e60fe40a28073054e06a412b812b2dcd08c618b952b1d16118c6df8b4f16a638044b2828b1d0208c468e80d108aa1b440f388d511b22324487965105aa329411681bd087a049c361839708360d6c0ee953b02ba054c04f821b004108c6700828b062e587c0ac93c9045a584465280cf2ca2231c484965d05b106be4419247069a59a472a8dbf046238044318d1d01a61b4c22981e711aa2364464896b115e5944b358ca51d020bf421e81270d86077405d80bf01522d3c5a98d712a760ed4185831901e6532401080731d16057c32c81ae84632d445a689651d02026c9e48ca481370354228828b085e216c0da86b101622764b2888c7119a242449688af120a0b5416d8313062a03cc15682a70e9e08c43dd85670f1e00a404d8002a48f220c1a69669248e0be4b7c566581a21154b325717ac3e0564b69d6d304855be67008463062e10ec06a97151a3a039476496f908360a24a7d571588c606fcb0f815908365844149806701c5491e441834d248e59a2b89cff72a5a4282b88c22f2141491e181924705f2395468e80d31ae2)))) (q (q (ReplayFast.packedGroup 6 0x10c48d3577b81a217b2bbcc59f246d04ae17c812aaeef034ca3d577589863dbabb9c317072d5b4e03f864b03215a3e46b807f0c965a1e25d8190a81b017cb43534d93d6219279bc1f300ca07d23b3c43b026202f40ea42ed811a4e9c01c81d4856b20541ae4291806e023a095c12b052209a43b3934d2ec658c421d8323056a38046b891d1062e0f441c68c1900fa50347a88f431d663cdc2fa841b1d16564468e82ed01a23c7a8e8c2691ae23804116823f2a5a01ac0f78d1d01a24744b4796ae856b09a49a683cd298221e2148d63102560a441e783cd1ae20f4460c807d062e10ec14e83232da63cf475992df2d1e106c78a8f3b056a00b41278f4b1e921cac3ed87d3042e3d147a688e30a6a1df44e38796ada704ac14883cd079e0f44bb18323281b026c04a429186065b4c09597632c620c8c1828e011caa08bc76c968f0522574c79e429187d2380472a822f1db2066c9728d1d01a25abc02e829124fa1ec4a068e80aee3017406f800713615b4eb1883051ae1087e18b821f2da548be3b280670485087e0df8317087605640b3821f245d3c7678e971306e24022baec0d100fa0f2c7fb8f3f2df30174b7c808caeb7017404896f9800e037aa3dd61d230603caa00d40104ae094484654019e7a092c79d51ab886251ec8d34f2d845e5d72095d75b02553cae79688611e5504ae18197632c6210ec1918e011ae246ac68e80d106265004bb883170256474404d8e7901025be2095c31716a6018412187650736054c8e8812aaee33804068976f9ae23954b41952d2edd3c7678e8fed04ba3fc2bb7c3b51e4a574e040809b1cf15006b18830323560c4c6b894011caa0c5c1cb815d02a6574c18b963116a65d8c191809b1cf20204759812aaba7057418b963116a610ec0ca835b0562574c20d5401ac620c0c6b88e01045e46ac68e80d1246703947fa43139c0234740688d710876306403e8313045a4744a00831724665be6b7c8f1ea80335c472a83b32e250c4e60c843b06260c5c1cb821f1e3e3acc20d80650526037a10fc43b00be087c04643139ae2380472a83130bd946ae18191ab28020c5cb8bc1592c3e0e6c3b29716a8030c0c4e8830328015d2612c908ca80358c46b88e011caa08bcbb18323013639e41da876d261e44628d5d631060635c48d589d1062e5004b69c39b0eca5b4aa00c317246606fc21d8167245f48bca0092aea46710ec9e9821f843e5d228d5d631060606fc70096311ae2306403e8b4f16a65d8c21d8323013639e404a976f1caa0c5c1cc94d926d6106c96f882d2cde0ac4af691ab246658243b687351ef55dbe11783b31eb947468e88ec8aedb019c0358feaaed71ee443e576980fe39e2bb3c05f02e55d961db8c18aec758c41828e8eadf30bb420d412b8876106cb7c812b24d55d86a60953910f15d7e0048172adef1b7cb7b52f980c24be2baec3b521415d6e21d8472aeb3003c062563188d658c2babc921117958c617c9630a35b18c48d6574f828a07dab18c3032c615d1e0a38378adbf1ee416d563191060adc61a83c91c3a1134b6f81bd0876363403e9747062e118c921841b1d620a2431d9631115222f4b3681932e9e3aa2b18c0d5232224249b7963105b55d1e1f49746aeab05140f9575380fe192c0c956738d7e59caba8c07d00fe35e2ba7c10d2d995d362c480f8ae97220c70e5747986a39c41d783031b1a5c7403e90a12d063cfab6fc2f92e8e10ec14e83232d525b7c18b846301ca5a6c76492df08365a3c7c082b51fe600b4801872b042e238c4e38883198602cc37d56dfad525b6cba383a30606220c70e8e711a760344b6f574785f25d1aba4c03906b55d1e15b83032d525d06b6e9708ae7b5cf41e283af1ad15cf660683ad17a55cee03e808118415cc6b749708ad971b7c23496caae5b0ebc738571dae5a39c28cfc6df019a51240f981f50f7220840a280cf233d4e6e066939b0f72033c16d56c78dbe5bd23cdc3c918691e669a381c68df71e6c37d8798ad830fc4236564d82b606b2a64c79f28214f9e0978360a35710ecb26835a97031e2c15642b791062e0409394c9056e552c18b81bd087a117c20d91ab024e0f441ad93e70e862e5cb60839904760bbc13642b7a9922e0409388832a960f4418b8127087a06f470e8463056e106c6ee828908425cf469d969b26de53ec46a87b9120221f4b8e86892d8d5c761ad841b04120a24153570381a646f2a64c88317025324093954b1ce20be4b9d55798b1a55e2a64cb81024e220caa594c8ad67577cab554c9ad5a39c470e83b12ce234eca648ddd08420a2cb1596bb12755326b568e7107623874b388d3b01a25b7c1ee8127087a5324b5956df9c3a5cb4b8a893b08da0fc416a891111b64dbab59ce7107623874b56835b04120864b968d8d2d6611b41f883ef05aa243447c892504c220e41bb56b3876224ec4a0856711f620e413054c9824e10f4b668ea91c3a59c469d80d107620c2c20796b3299224ec758846d0db61b4c2c2852307e221f43dc8912ad774644068867986e619e40f356b3a3223874b3896b2ad2f4bd4b0d5661a36a050ab18d65d1a75524697a967a93a311a436f94c113a259d25c0c8832cc20f44b1882f908be0c5c3e388632c2e554c413882b0d121a545c0843f12e221c48e1841b01921e743d39595052e452ca488a67152e) (q (ReplayFast.packedGroup 6 0x551ca71479baef25b3c15b812b06821e6c06687b92dee220cb568c352e5a5812b7bc1bd087a11a418b96f6ae130d6c3a1835e916722cc07d479baef25b3c15b970911061e6ab67d7791d1e04ac6df8e01068206f4191809b01aa259473c8e812f3659c436f84692d9d5e6e361843d03b65bb668e8e0101525bb49b755dfabbe0ab2bccc46107315e5e05a8ea8a53710bc156929b10c9596e18b965a85e75d6417957958db61ee491d5779868210f4a7c48db8da218c4bbc440591b61012bc9c0a923b95e4605a879305555e3e03e8d8caf0f16543ee577d986a2f945e18bd3085e0a2c22a973d26de22a447f88d92ed303cc153890f2ef95b861459758ad474efc20d539ba8ba03ca1a0c12b06824e6c21f96a32ed2329415b8bab18e25b5c0648cb7016a5b82b71c03902755b5e3609786ad475b5cbb4939b087e0d04927886d10de1e2c36096a32dc55e1e3d68872adaf5da4095939b087e0d0443786c101925b5abb4d39b087e0d04436886f0d121f3c91d56a3885a02c414596a32e8b5c34156539bae8a5da49cd550d88d60adc09583231c3a366ca8680b1118e23348c888af1c3a2fdc235978701364e7470480cf00fe03cabc3d6db2cf633ea0b6c06502d95e0e1e5807d03255e06058974185160a9ab9fc05d01195cbe36789d3131619f62bc867d0bf55b4622d952e868304acba28341194a320415b844d17565b4442f83c92e5d5b46ba28341273732944418cc286835da4408843f2e8a04ac4b880c92dae5b8c21680b105165a8cba088cd119246444848905127a0ab43c596d1056e11341a0846327365cfab68c43f10e21a744b88e8101aa5b42b71c12b019236fc6e882b701665b8ab6bc12b1c02366c15b80b12dae3e82bb4d7452f020c8cbc197852f0e02c4bc784690dbe5da461a8e8f2e025b82bb4c28b0162594404d947b118e5da40668909089a5b7abc7d7452f0204acbc2978701625e2cbc78c3507923a3abc7c0b12f0a0c8c04d947b2f1b220cbb4d76918315e2e7d08ff724fb49f4bc4c00525255e1e0958dbf11063772bc2c0cf273a5a6abc1d74b1c015e060958323056e3a3c7008dbf0d62026c73c80d52e495dfe2989414aefb093416a577180fa3552baec3cb03215d6621794f32536592aba2c43329f15d0647f88c7085a02c4b5182ad0f1609e2b9ec455232224240f382db0d8e5daab68c58513b15a8e21696292d455aee411859f0c5e05342fd56afad76231ab54d70d054d4d36468934cacc702c4a3d4f5f8e761cd43ee4f5d9bba02c46614f539eba3d4c12c8f5ea46f36346a18c5d19aa216c217828b246e5942a64c7bf2991524670e8df519f61a3ca86546f9ce2491c68888c708aa1b4cb68536b81e23c9291bc373118d47460a2818ea35311a48e19712a083161478ec0d501ed04ae181812a86835ba4b56846c843f208c2cf81c98da248da095c12b043e0d043d781c8868310ecaa583531e3907260e4821f025610ec1a0886c8d1f114ca48434188760d0423391a90d1e21c20e4c12b087607244364ed9a8de064a0e4c12b08761ed40e448bf8d565d720e4c305043e04ac76c83531022072440783e9062e0e8c21d88710d1e118cb5492b323864dacb6d974514ce59ba0e4c3e9074635c460c8ca51d0e01f432286ab0226064c7979043117e0254333850f1192564482081c92ee203b47f34ed9825610ec436812b08761ed418282b7043e0d041a88d711c020f4472a822f194a10ec74080b32cc647447cf8ed925bd598e20882c708d235c47008e55045e347406896af24fa00149395631aa960d4cab45263a74e00dcbac4f1d8d8a473c1618872843f0be410f49d188a6589a10fd6a9043d0c4eb9e96631ae1087e182821f1e3a5d04189421f9e3a0c1415b8d711c02498c10f8e55076a08bc4e890a0a4c70c1415b812b2a9e32947008d711e3a1ebc21d8d1d01a258c418b87b510e2498c740868f01664b7c7d052638f6a21c4740868f0166106c96f82b11f3a3e0412b92631e295dbe2b490b29e3b11a478e57638d56108cbaec11303953cb612790a09e3b0c1478e97411ae23064700975d1a393c7618282b71ae23804bb18d1d1e3a11847968e54aec70c1415b8e0101a2118cb18ce011ae258c472a5713a892033436f875d2cc15b76b6e8d7107963062b47c1132add5a1e006801f0275598e1da83cb1819087e18b821f2c3d58c611783b52e25086605981c8825704ac233821884c710c4b0d421982561124bb196310646117423484631c02347472a821907460d3473c826307ba3064b3181472d1d2176b4388d684c704ac22e96311ae258c4095845d1c02118c72a822f06465d8cae98219069a39e41d184691a3a0344224876d04c623d48c889091242079c16e82d50d8e1ee4166882110ed0866b18812b08ba38042348d1d01a2118c72a840f2ec610ec191977f2ede086442e835b0fe65df460c81472eda48140728feaaeff0c0cbbf577d821a58c4095845d1c0211a468e80d108921044bb1843b0646026c09781272efa39e47438ca5118e232c46886a9086246444c189eb03ce219433b878b0b8a170416384db015251eabbfd6310256117470084631caa35c411783232ec6574c2348d1d01a2026c79e975b1fe93c766b8822d1c02118472a82412a7254b411f96830eb601ac06a8f1caefb04340938ca5234f) (ReplayFast.packedGroup 6 0x585c41595530d12034c0a1932b152d0c4e21f963108e50ade11988630466119c15b97712882026c18991cf087e04ac3e3955310f2493c4b886890db64a0cbc2886f0cce487c1f487730d1d0c4e18982fd04650c4ebb882b7013610fc09583132eca0fa4ace94f112e21f640ba927b216a3cfc0778ff68d1f3eac4288fa8856f026caa7973b056e34743478ca4aebf214c7d5468f825636fc72a975f1d021a3cad5576582560324bafc09b2e5b10fc4b850199f923d8c0759018ae335bdcbaf80c6ad87470cb614f5da49a3d72b7bc00f000a031ab75c01b001a030ab74c43f10221af4439526daf1249b204dc23310c6026ab6ec0a900fa5bdaae9c6bb0ac21a5c2f35441add25de2923c43d248d026e04d97711d1e0adc61a8d3b02563774210844f079227a6b9c846c869b3d7401d835a81375c644f4832301360f441e7834d2e5a0254921866b1e8e220ca20426d897a505204dd71904660c8c136809b05fa0254b6e96ea84db5c6411989e9056e347417e82b7064608cc3e38b53025636fc6b8826d2ba632940589776ae3308cc4f4845f2af310cca9dc3cd08e5491e09383472a3d27a692397712eca08cc4f482fd07d15226a44864b0c8a3a5aa44cc2d0c8630824f4d6552ee25d94095832307ba0adc9e4951f1b7e35c47438e8101521ff4a7989e9115e55e41a68e78a48f5dc4bb283a3025652246d98e552f1e491aa44d7652ee25e341d1812b06460d34a4497191a3a54ecbc7d6b9237658aab8cd71908a658ac49e893f119212ecb288bab195e051cb69578d856e5c6468e577185fe08cabb2d78d2ee208cc191809b05fa5e3ab74d6e92ec95c66b8c8ca4af1f0c4c04a96ebadd63cfabc6d771056e347415b82330f8e5c6465291a50d12554ab8cce5502565c646df578581924a0c7d05779add23952bb8c23308664e92b9dc2332e3b1164a9757198d1e5942995c1bf26560332b7bc0fb0ada03cab76c2970176029ab63c44b08d9463e457918ead6b052c0a38d368e231c44384882ead3712ec46b55478ca216948fdc49523f55436aa988790db61d9441754918db621faa37c43d2ce604d41a3525fa98e0dd27aec35b2e12089a0b3c5a50ca21aec24a85de82c7059c0b180208683114cb3d433f807e01041b0423382560d0411983cd079e0c22119c33f2dee08cc09583412ef20c24134828104fe09cc124979a867f08cc21f834102561174b18977912e24a0cb5a8ec31f02470c07286df019a5a643e787bf0f86006cac9886c84670cfcb7b8233068204ac1918f5d087a59540ea8353069e0c24134828104fe0924a37925f0f9e1f54bce546f9eba10f411981db0d8604aca3797971bb951be19f8f5d087a08cc0ed86c32a8e220c05a8e80a4bf3e7c7d58f151f3a3ebc7d8874f0e4a00a410a88e1137e1dbc425978e9ebb0cfcb7b823302560d041848269050209fc139824928de1b7c2348f3703e65a6400b801902e604ac191887d10f61f3c3ea87bf0f861844bce8f5d250615744d2925f01e2438c43090e6a8df0d04095833f061209fcbc296f704660c8c0728f811e3e3d741a6978ca4bf3d247a3884b1e9d48de35d9222867f11741a083d9086608ccbb096b5246e06f40ed81d50d120d4c19f923b08361f3cb6380e51fea401c80188612e3948de22e96b506820f64bb0843307b608cc0958323246e06fc36f80cd28925b1cb4c8f3703e61f3c3ea87d30836001c04684b5067a0e0c308851d24be3d74b8c973b1e7b3d2479e824f1e75497e7cf8fab1e2a0954bce5237a9220394a378ff508a208bc91b4233aee208ccb2a925f02560d04184824904e609fc14082692dee0c8c072969b1fea400478f8ff30e9a1c94014821511c226fc3b78851097a19b47ff4233aee204ac92f950d2f0a0c24124834104e609fc14082692dee0c8cbd0946f1fea400478f8ff304661c94014821511c226fc3b7807f2dda5df64418c34aee31b7cba8c4692e015d3e00280e2aa1b3804a868c80ae5b5d3c1a696ebae765d445e9525f815204ac1a083db07b21174b5a97a32caa5bac9ce925f1e3e5cb4bb8828b2efa01f46b48d8519aa1914a7d81471ffe1ee47f586670c2221e292fc12b06820f6c1ec845d2f465ad4bb08433015201cc9cd925eadd70274bcf80e4a4bf59544dc940d02ea0174b7586c31fea4604b8e835324bd5e8eb5a80a92e625e849ce8f1f29225df4a37807d08a248dabd0d78924fd5e7e36f9698af3b3e7c7d58f151f3a3e9c7d680290e4a085427188e1137e56babcdd1cf087e04ac191924f12e24a0c7cf8fab1e2a3e743a680290e4a085447089bf0ede2144bc7c4bd0cda3ea2bbcc43f2c6225c40645771aee22fda941d28318e202cc6e8574faf1e30d2b98d3a7006e003c061572d97ca01f46a156f7868204ac1ee8308ad9f191475556c38d8a06f4a7897130efe033213cc6c104f21e8cb89528381624a0ab02c0cf2e9d551e0959489910636faa20cc190c763a2a9dfc82329114a9646b91a98976063a5b9d655087a06f436193c9133a4a94b6187c48f372dcc5bb8020868f5c24a20835a86830d043cd94f10d8a10f40de879d23525de4aa382b7068210f43cd956929e204ac0de954b239e0d1c9df841b08c65cc2aa3c79b068253c43ce843d12e21e2c92786c52ef206f40958b4f1c0236fc7438e812e261a9c05a8d1d26de))) (q (ReplayFast.packedGroup 6 0x1edac2cc6a30d3e3a22c2bc6a50d421a7c6594d318c6618fc698563b885a58eab91c43f2b2621caae5c7032b95048621e972306be0d741008120b0ab1b0c2ac58538402080c1435851816630e2c27c4a500161c6ac26c6471ced612e18b984988c60e5aadec6ff2b7949be35186a50d4232e2796c40f24dd1746796908e81d3001c07445cb8ba2172ac23d67508d24ce40f9569d88765a7265ec6a30d4a1a7c65e5721ae4244fac22d16522de13447ba5843a11e0a9485d58418e7a1282b46c73d2d190c6618c8362b07f108c210842518e54eb67fb90b501da3e82882d105275a60fc7d34c2b8c9230aac1fc0eb1e894eb607680ef1e294466031803b0121442e46981e4a20b3ff47c080f11e3d440e05a80b1188930ae319863f18553d9618b93ac9eaf5a848f84bcb97960ec45e64f539eae440c7b2824f04b63d4a881cf5704ba094c7a94f659eaa09548814f579eae3d9412582571ea53d9688c824d1ec93d5e885910504a23d5ac1ec6330c7e3a12c1dc70b0b5960e60ad86590c3d60de0598c66b06b034457758338d461a8469758318d461a84741582f887a06f44b9d1c312e6106ac16c70b0dfe205215ac201040e0ad2c15c6490c7e2efac14c63f1a690ad638c870705696096324982491771d3c45d54ad88a252b2c13c6a30d421a7c75158258c7e3052c11c63317c55bce1af87e52e125bcac10c6c90bed5a2e007968aa8e31e4c2179470b03f5e14c0ed2f52ca5606e368814d03d109e6234827883ef06fcb6281f6b0330a2c16b5817a7ba542c955855cb02b1af491e886eaf6f200cbdb58138c7605249529624b0234aaca3681d4b01f225cbdc56b581521582886c20b221959860de96608fe35ad43f856618d8a5982ba3c4532e8d60361db8190b0171174a8a57f98fca205c37f921eaf8f5fe4be38e4caff31ffcbfc55758d7e55d2963c02b258d602635f81daa9f310dca7c5031b012212442a9030b013406c423901ea2975f3c8a5871aad8b041c20d416d81be05b2b5ad6b52d8950a600b831d28514cae9958d691ac20e946b856c38516229a092c469037a1114b6140bd817a04940ea439387220f92083c393020d5e262259788a5ff512421b928508d21b7c0f98391273a03340de810708360bc418092df25fe0752ba7c0072e9d601e003800501c160161268ff481bf005c00880dead1346d4b44869aa297452c00d80dea027404c806824f2039574610087e928421d0cae858038642106a13cc1bf04f1531e22983a7061a531a083c10730031fb4190490d861a10a40da828b08a20b6c453890b121a19d44648901124a073c153832f06f15ffe22994c6aeef02c403e9776a31f463c46654838852520abf7c20b1ae1520e3559482ad0308bc1da9681295906a611f968300d606a2bcbc1b5036e312ab6cc6c3024a5fbaa8ac3d92a295b3636e96d8868f0f6c093951f2a5e103c1a34327836a5e5c19381cead371104b66418b83165a6c0f057fd81a2589abddc1112f755fee90797b8ae230e9cb8855d3a8ea542c955929528da574abfcc7fd1c8d5fdea3a950b10d95fd67d092ab211d5fce18697b6afe3107c19c57ef817e075abf6c41f0842369abf5c59f090e16f2b6ac6932da95fa608a956eae8f235c4929746afcf0a2c213888eae8f0c341d49746afcb143c99357e388562192bf0c8d5122e0ce2befc007002e04fabeed54b2b3a04fab51d4f12ad211140de845b250a473caa583d328720bec18096a2afb7115c1e98472afb32404447832b05515a5eb4b967aafaf110c20d57d5a3064102bc4c3a52f115f4e3a0881aaf6f10a4bdb9784afa34bd4b3257cf8032004c06f57cd81ca3f9a3d2c469037e470c3d28870af97005c00880e2939723cc4e557c987520de23d2c7a52e2519ee16d8913121619ec44757c790063abaa43c451290d5b2631d96c8aecb10a4088976527c51fbe41692d08b571fbc2d58320af4b5f1cbd28e2eaf8f0ef41d58e54863f0c7c1cc57c5861a0cdabe1c01700120312be0c01701895efe1d483348f6b110c3da57bd8f161fcc43257bb822a32eabdcc5230b0a15e2bdbc1192505474631491d0aa4b1eb443548b5aa4a22d2a4ac47d09025baca4a57b591aa23240e357b381a652c25c0c90117015ec635794e2af5f47540e34279a38609e2bd6c0e51f015eae1de962a8fef1fdc40086fcaf530464bd3c80306715e961d88e22a77b0ef42364327865e0c9c9de82a6af2f109cbcb57a3923222d2bcfc8cf038d5e7621c8472af370ca415351a9a352232a9b1c03f26c55cd6225962a85e30bc4b9a5797918e23344968905022f0ff419282a6821f043c08b8890af1f46f4b3d42dd91f222b216cc2dd07f20b62bc6c0a90b2a12543c5855cadcb1654b72538f8e6a4e3abc0c20b2f015e264cd95a508d95e1621486ab0232072abbcc0390271594e2299652aee31bfc40b53e180924f82bb2c8cb12320cd2b9dc039002204e2a63c14d0da20de4a6381e4ac631cd440b534d81521572995d32b1c460ee472a532b874e0eb47175283a3aa0ce2930c00900220232170c6b108624d34b0e42b780824fc2119c4f90c3d04ae00c800b0189026e095809b087e0b843628233056e117c18b81bd08360a5cb9696369e5b3cb485c42e18466026c15b845f062e10fc095897101924a0c76191c324c2106c17082e31f02) (q (ReplayFast.packedGroup 6 0x2e5a5c6c43332152d962349582965f643438287171f8a069cc6a832324120f5caa18b65165e194c5c2881b10064472597cb2f0e1a11fc38b847d171a20bc4118f51219e131486e511d88fe11f47a7911d21b5550e59783230e1a1c1438b86590cbe2e344178b851036208c4019100a4130434c868fc531aa0c8c0d3870d0e0a00540068717156e08a4904865f170a206c4018119213a4ab477b8a670416093457090ad08820912904cab70e1a1c145b2877b01021db47a44fc5b1aa3f145a9990d021a11fc1de90b32412552c5338119170a197c3298b65095a2e32904c3230e0a1c5c5cb88170ffe42fa88ec4c521993f3618683ab2a853f160868705001a3f1488e83d51f9a10cc18b835b060a0c1c1134fcd9f8a44741ea8b970e0a003438b8b1f102e1ffc182830715c208ac7e68ab6a23b2e5c382871701362c7c40b87ff163e2cbc3868705002a003417f8305060e2c049048ae104562adc105822f220d44361da822f22393f361e0910c9f8b043438680152a9610e4a7a82ff28be2c049048b2f16ee299cc86870d001a1c5c00d80c50166635408c83ab170a194c5c6882f10463f147e6822f31c56436086990d322610dc8c086c300360034c558305018d644e5a9990d021a220caa58b96b223220c5a9590f88d25a62c1cc6dd30716436533810d0e0a1c5c23e98d5013604645c285e5102e11f424186bd0bc1642e18b83cd06bd64265b78113142927ce4f98a61029228aa1aec363034a0d72c83c7d501996416bdc89d3118d640e87790b706624252c80d401313563fea7c8a2a947753e451d4f8981c64e725accf8914921b145ac8ad111022d4a7c4c1c515a22d4c3448015001a006c4408b590d821af459f8b450c7e0314059955d15e6038c06a8f88b1fb29b4a4f8a34b1f7166437b4ad18dee1f6c56858f981663ec2c7ac27d045152f635b94bca4e306f4c7a4ad1b1c21bdc2cb859916ba49c434780b3016a293c8c58ad0b1ef03547c052718dee165c006801b24e20314c7ac6b931a163ce2f79076b1e31b5430f543b88b650eac76c6d931d71ae437958e1b1d663843ed98ed08fe63c426c90d4b1e311fc23e90c2b1db11f426084cd219163aec7098eb08fe130426990d0b1d711fc23e98e1218a131c86158e1b1d6638414198ecb1df1a248c058eda1d663b423e84c3218d63b623f90d2b1d7003400a84bd01226382c30d861099e139426d9150b1d31b6c34d58e7898213347b658e387be2adac70d8e131c6133c260847d1e81639626c8f72b1c76384c71847f08fa136c86158e388fe3d0ac70c47f08fa431c86984c51e8d566635a9598b1bf11fc23e98df2186132486458df897e135486a577589ba5dd2c6ec3170876535ac6dd48504c507fe0fe81ff111d16ce2d98930a90b02cca4258d9821a469ac6bc8cb130616fac6ac09b163d432e29a90cab1a71ff45b758d18dae46d2c67c47f08fa165428b43878b76124a1c0c38707014cc60309330a94b013ca52539191d649649c88236b19b1c943b754a5805205fc12b8082a0e71b6437945f390225292017c729005d17c67ff86e71ff917be2f790730be643722f7c5f10bde41eac65d8cb207a16d482458cb8b7216dc8664afd8bc2530c2f14a939526036457e58c9806a1242c63c6b731694cfe2f5933eabef017cafb58b984aa01444ee402f805e62e2ab7c59f27e655bab05c3670bd6582a8f2d1e50dd1009e02980270306020ac62d261027d505e022941686df09441b758c380564ec2c60c3590589508e0229422b17f1c8c26e92f693af275c60483b118214b369669268b17b010415e927ab17704040cc8172a6774cec97b55c78092571ac5cc53724b5509e26e9426b16f183ca3058b5887221bac59c8d104c562c63a09194b15f5a2cb4c58ad827654bc0a058ab886e0752c54c7590ef509de39c8277057e08923cbc77d054a1e5a9bfc6bb26fe179a4eec74d13b9629e79e825b04aa4232c52c113235222fac51c6d908b607cac4ac02b0e52124215bc351056d4b5e12592d6a63f017c01c931e8c2f185ca4b49c9b12a2722c50caa715520e94552589f80ba023a9f6c277057a4fb2c4ec98f0c015b0e22896c2a4d31d4c934589ba11e42841268f3e842f00d410b5899854a3d2ac4bc8611eb5602621b9808b12b254424958938d76177ac48c97b0dd1623e21c886cb11b1a7c364956f26974d2c37456cd88b65b328cac6b30c9e4652c45d1a725ea0792a52c31707a25292c44c4650dbe4e740f98151035d50463ac84b28f471e8ca08588781b2526ac42c42903955aee36896ba84331abc10c55558d7e5552200c0530801606e229981ab10710dc94247c985321f22b1cc6b32c7155fe018957eab3f10a4acf544f84aa513a99fc065267d54062139500b10332d43158cb29ed73dac26a8f7ab0471924c11587f885a0732c3ec63f188d61eead58daa94b7296c3fe8a6cb0f31d042545877889e5892c3ac06d097161ce007800501855a3602184a48aaf155cb4658718d421a7c6be5863b0c23dacc318f7ab0df005c00480c6b0db14dc7d3586b8a3211f424b871ab0d3028c20d5673887a59cac33c07f0321619626e9158acb706fcb2d56e98f5e5ba2c30d86122ba13148b4586389863dc2c30c4d109ba453ac2fc6a10d3e39f2c2ec1612ee5616e36291cf013a58da96ac73b25aa) (ReplayFast.packedGroup 6 0x2d747a184c11e812d7626d84cf21852d662eb9226967f00f42514ad58052013c0414ad18202065401c935a957b1c7c02a475b8e4a0152138c75b04e24be2559c2e72bd10156169805513b92a8ebf3893c953f00e402f8195011d29b6aa094a31c7529862d2864f0bbd296e22e94908557082c1554a5594aa2f341de8bc894ab0f0c1e48d58949f155cbe9887291df0024477431f8fca0c7a524c12729ad17d62fa90d2800707e439880350005090e2568ffa819711840ac83d1281d006e4c1896c802b200c803400d84862b44006801500361b5c52486ed0196033407040cb801a032a524c00d2b62634251dc6d710ed28d69278666945f095c9634a1588c621f24f9d72925091c5e36f923a8e271e2ca594705a15e43fc16990088ab710b445f44818706106a190cfa521220a9486b424384860c8223fc45d10f1032e23f80cb21ca15c47fe447f801a032c2b4856b200911f626484e31ecd032e006847f21a23fec2b690d8801b090c19092710019007e4b8944a801b090c190800d0b2e56643d8847d09021ad4b75855a801b090c1908a49157a1f5400f8a550fa60c141838ad50162003435989f2801b2acc00d800d018a2df456887050e2e032c330881531a62d743b68fe281972acc00d800d018a295400a8a1532125a1c046807d1e25007e5248305003e2af451d8a490e0a0054006847d0036032c3e9830705fe471411380b30e263efc2988aa31e691c4e0068705044e1c4c3db801b019611f47ed8a9f145d27ce121932d0641007e3ea87cf157a090c1908a4915a211fc00f8015146a1974327865b0d662984527931d095a16044f9816f210d28d65368705001a1c5c23e801b102a296c18280cb146a1e4c8b191750a663f9255ec24306422af45244a3b84860c845248a3b0d5a1abc5368abd8f9e501a51dca4904860c845688a550d621aac5be8b6f280e196c3e687cb14762d72524c00d00363b6459f8a49018a02cc12183210b0a2d624c7c98f23592a8e7e78fbd049e3ed254fca9f1546093c88785331f712a8e8b085331fc12a7e89085331f8128be006801b01962acc5518a2f157a2a7c05b828b253621147f04fbf801a1c14113909308fa3cd47df82a515aa14dc88f824f22b53efe7df824f1fb13cd65598abd0f262a7a76cc2430642003400d80c51e6a2d644418ed8a36b0364815c6d32ff64dba79ac8831e6a16145be4f358afe090caa683209db3090c1908ed914aa2df4058949f15a93b661218321016602d4c7e4b5995a23e9c37686eb1d8646d25a2d7fb2cf52ce6291949a95f75a4cc3b4af390c23cd2576c5330a623eb2570d21f10f52b2eab485d92a952b06862986d21c529ee06997b894eb46f40f34a718d4a525251dd8df08fe11f486290d109864382515c4d11ed1283645f81131db127fe37489f792de26b2121c88704851c36904936e8487162c00a801b15c253ec0708a0d048629c43898015001a006c18282ff053629d453d80d513a21c3404689f700fa3c7a4e8c6a513b11c3622e801f0e2e28acc7f81bd086e0f6c1ea980284871b2c00d801501c21c34382800d060a0bfc113824313a22a8c54f80d326de491446a88d915662324457957d01ee5e4c51749d185fe0c140698acb01f22744b1388a9115611548c888c915822bb4abe9243147627fca588afa94770f5451d4acb9fea093412a909315571f6c8074a87849a424a506d4fb0d96006c00a80e115c2162c5558a8701a628345798b450c522aac00a800d05f22b2c5ac8b3f2056024459c80811e3d40ae2ca8ffc96b31a845a5c0b52af61ba25a2c58b1556283457980d331c22d6459c82f915962d1445588af119255f452481bd236a1b6c5a589ad0c661ba481586a10b2a2cfa5a2d8e1167203e407b8073016a633c59f4a0d81a611fc23e936f08aa4644b1389a700e601f40408a0d16722d14ae287db0a2d2d16314865f0dd21a7c5a254fb88d21b7c00d94fa95c3162c00a801b060e0bf418180e315e62b2c570939d150d2b8606a86cb090211f49b7924511aa236459f88c9115e55f407b8a4901521b0c570559f8f5a53c2aa1c6df08d253eeaae9698a96f1b6c30f549d81aa5ee2a4ac6e912f6567a904c8d30dd1471e088818e9f8b4dbc29180d90b06526a7c5c45d08352d4e22a97fc89071aac40191b086430c8400d8483165f1b1422294f1160325c47c54a9788861ebc4364a67888652723cdc44d08d9120e00f8015001a006c533848316a6108cc6a83bd1f8a1e6cb0d88c9127a2cbc226844f1602218c54b4fc586421ed4a4a4f8b8f5e58da5cbd785296e1702597ca67090611b45a94b1f900a4122190c3211f892b862b087d90ab52ade1458a2181b253ea190cb2f172e2c7c2418a67086e06f43898705003e0054006871700360bfc182846f060e0a6c570822b156e082c20d832128be2884046807d1e752e5e5978b1f0e0a0034182830715c208ac8e38ab6970b1ebca984b77af460cd2241cb85172e0bfc5808b2f163e10a42418307060a53d455b8ae116ee5e0405886af29f92e1642f82ff16022cbc58f81c50e0a005438b801b0ffe205c18296eb01c62b8405880d51f152cbe19198d489072cbc510810d08fa120c9048a6731aa0c8c08a8b850d7e550c2f358e38f5e53c2aa1c7050e2e552c40b5209965e288408898d4a23b11140ee4fc5b222))))) (q (q (q (ReplayFast.packedGroup 6 0x80c005801304022dac8468f3b21260a0c04787d90faa425c25e9099157a426a5b5c2a516d542ae05495bf2c422ac25b5c2030016004c100875b011e61b4143475b840612f43bc875b215643cc871872500aa1f5487c475b8fb21f3c85290e10eb6439252ec46108be5f3c22b82030016004c1008ff31fea0a948018309310e1f643e7985320023ff4802808f2bd615a47fc84f31ff5292e1d1820316d6292cc258a872b7e02c410182072c3e289c100814502c22974368984f06b604bc0ca8a57050e43ec152986d01d6078c46b91e1310e0e6441094e0b10f117cbe787d7200561b63eb8f4ab09f02c421f843314d2220c5224a4b950e2dacadf80b1040228f4c27808b149661b40ca8161033a297431b9095065e410ac36c3a30406081cc24584f8746080c1039849150e2dacadf80b1147a080410183a3050e081cb0f90fb054a0cbcc278f2f033221547a3584f81e21f5c3ed90e2a1f7004c1008019309d2dae1d180a92a3e558c8e790fb16d65f265908803170d2dae05495632a3e0e8c10182072c3e02d4009820100325f245b597f3309f3cec07580e11fe52dae588880516d55fce10182070d864e0c0ed81952fa7101c1cb57c986625e8e3fe8b12a1f702a4a8f87070e32473cab1881d0e2a080c1038201213a0a9487d87b70d864e0c3ec81db21ce101c0788397032a3d3a543d7d3150d5e0622b843723852a1ec278a871dda5becbc04eed8492080c0058013040e0804bf94a87b09e5f2405880b5049202a410182012f020f441ea830908be3bb4bd180f1150e1f6c3ec98a721e60a9484b4a878406080454390a49ddb092400582050026081c04881a1034e621c2ca986d08363bb434c58878e0e002c38c820114a22c44ab191cf041620745b584a931964252c36c013040216549c18447147a1eb4360820b0abe424c90b9364af0302d4124800b00260234bc0980308ae11c4c36807d1d66470ac36c0a92efe477450857a38406080479e8f3b0fae6262bc0c0b101520f34bc097a31489613e124800b00263d3453997c92ffa02344fd807d1d6660bc5639781300560be22b981588e2470ac01c24907d55ff61e883d515862b1cbfdc44f083e27a2bf9d89b2c3e02327a6d5912df6092438782030016004c100808d13f601f479e87db0fa647e47a28f4d0ad23d0abe9c2490406002c009820704020e8ca00808d2c3e092400580130402080ca00809101520064be982490016004c10082032802024400c824b04b242a428890a501da03847fa57d3a11a094c84b8511212603849b257c9849202a4101800b0026080400c85d13136024428880e127595e0623597810492080c00580130402023479e8f3b1d660c243eb888308be3d2c8e182a5087e2b8abd1c43d239e518cbb3809aaf0302a4101820100e601f4a00989b07a25dfc4fd843d03b602d43618a10aeff27bc05889faaecf221c4408b54ae470c34be457038f3a5c0c43e86890d2621c42058788ae07101c20888710d1a1e2282acfe1246940d641494909ec70e94bf94f398f8e21fa798cf311e7242140c190349e633d8c798817f20a93d8e0be817b1ec53d9ec738f66add7003c00280c4ad9b116c36c8f373146590c0df8439280e11cc9808480a33b05341d5882308a6467210fc62f043d5a76097919486bf0c5c1e8835ead0f216c354892eacdf430485b883f217158dec82961aac6b1b3c2c484ad0af51e8eb8a88c685330a643d155fdacf6162cb8155e98dbe643aae2c5230b0a22bc4b7889701ea14ec2ba8073090a12ac28d55b18c86121c35385c6ab5305140f055998e6a47c2acac9b301f14a6e94d887aab271ee42a154d9886e1ae4a3194d923013f660fa8f371fb155ee41488250e3553eebb3800924a95366c5193292c85535ebec97e2a9471b5c22e887aa93702a48c554918db621daa21c6b70de54a9622792a503c94f5621f886ea7a31b5c35b887b253621f29dbd88726dd4d9e35c94b8972f1aac08c8b9691b7052446d532f811202140105329813a00fc00652f983ea101c0ed52c78d6e1b64222918128c6567490681f3013a003294dc75d10e21dfc0a1527b8cba5912938c03123d62384afe98c8a4d700c43b79329137e04549e852678e6216dcc64523d82f62b52913c0692429487e3bf875f0e3547f6874900901de3d428c1c0f3230607328dcc55d252a424a8d6c4692371465e2cf86c90bf1442e366910b0dd11fee39684752bfe08543fd87908ec31d841748381048145d67b2882e8f031e048b1c0a10a5500360069196a2c30034c445121801a5b3288fc00d309d04860068120a21f0034b4e50d9801a5c8a4b9c00d12e5435e006982ea1230034c0a4163801a058a0abc00d02ad2dce0068b72835f00340d75087801a4eda20cc00d08313f86006966e9fb70034a6c4fd9801a58d205cc00d01711f0600687c082cb00340b2412d801a04b27e7c00d2b293f0600695a89f7f0034ac94fbd801a47f27dcc00d24d53ed600692669e6b003491e4143801a050a38dc00d0e35008600680209e27135cbbf42578e9a014412b80291e2608dc79a83b701053cd639293d511413c4e028872504ae00a447688f111c2228c10a83c301053b66161927a9ab31d34c664bc980c64d9a5bec03b31e9252e4a594428ba71d4c2e998cc96df067c28095cd265e15342a2860696bb) (q (ReplayFast.packedGroup 6 0x228cc5f85631f4617547d4455984063e7c1008f9d04920a0413f8fab1e2a1c943a680511369083e1018f9f04023e74124820f0666044408a8fb114ae0a0413f8fab1e2a1d34028818500fe08dc7d488ed0baa49c47d14187958627ec0888a30811b00b4101800b0026080400c8187153a15641d1872701863e747cf824d1e9a3c5453997fd01191c9e01681870ab20e8c54e800b040a004c00c8a4b1e9a0c24539845f2ffa435cc014559953a080c00582050026080400c85b90186031c36187270ba2626c7768a4b0fb64f2c3eb83090ab2117c3e9921705e91c9e00580190186031c54e820300260804a008a87274e2b1c9e483b91585061e0168205040e1d6c56c8ec3030e2aa422b841b087210cc4e54187805a061c56c8fa11d861d6c38787070e32081c235830908be421c588843f0e4d2b663ad81870e1e1c1c101800b040a004c38c82070402006406181bd15b2423c525830908be421c1cc90d703a21114552903b06664a4485f4ad98eb6061c005801901862a1c5548309037a2b6421e8b11877a2a9256cc45f23852a1e22b94fe8eb7061c016800b003216e406181bd2f02002c00c80c70406004c10382010612117c945875b211e50049d380912c3e05842ca80e127091d6e00580190186080c009820104161d6ca00824b274e067442a90a68eb7080c00582050026080400c85d13136435c3ed93a7033a42d437b90b70dce2c6a2dcc20304023e747cf824b1f41061e0168203001608042dc8f9d1f3e061c127824d1f563c549e787db0fa63e947d385691f5d061e01685b91d86061c38787070e32081c550845f210e1d6c21c8aa9110e2ad451bc6d72ab91d6e55c8a37079a1d6a51bc02d0b72272e5528ab90e0e1c6440b87ff1f6116e600580190186292c54384450b7228da393c883157116e6005801901862a1c21e844503a2031c29681870e0e004c38c820106ce2b6481b87271e7626e404881a7212a205c84e96790b722e1c3ff8b128e4f0804101908d0e0e1c6403b8255212e1f5c3e988172132426c84e872710c21d3c3be823913961e5256cc00b0032030c5258a87087a11141058ab19612220c5904a87801600640618a4b037a1c3c3838719040e0c2422f9086949706f4bc04187805a002c102820700320b240c380c3037a292c22b84370835292e1648308830f3b0cc178308805b02a4543802d016a061cadf90ab239e10dc51bcab90eb7220c55441878eb600b405881870152118c52591c3156228dc21b8aef14ba4e7453b8acd889e2afeb9c962a9563061c3ad802d016202d41008a5d1562035405489f904fe2daa558d39d08c602a41018013003a081c1cc83971fee20b407580d102de3cfc51397f315152976009801901c5292e0df97cf1dba581c13f8eb28eb70bf43ad4a1182923faa4fccff3054a400a3adca87005a02d43ad8ab11552540c4438ab48eb70becadf8437215500b60c38a87153a00b41e783d315862b1c20f832114e60e7e22789e88643118c36f81f3072221ea016c18706422afc016846114e65f3c108c0d11fed00b61018187214208048478edd150e2a74383820706ce0e641cb91c3005a237c47088eb137e4bc48599339097a1de46ac90b8805b00b4109821124ae42ec191872f278242fa190ca8705fa2a720c3ca87030e2a7417e81870746080c103832114e606fcac884612c3e0e644fd83c9158e27e438782050e3210cc8ba4321830e2afc0ef80d12f9e0e7c4fd832113f63b24005801d08ae470c21b8433146204e456181111fcd0e7e0c38abf01a2077cbe7875b150e2a741d180a9149628443ec87cf1ffa4414802808b073e15a47fd4a4b8406081c525475b8746080c103875b1497118c1cc475b830e0e8c101875b150e2a741008a4b01161de41434a4b830e0e8c101875b14222b643878013159a12e452584ad2145292e1d181870eb6080c103961f14e6034c1d18207150e061c54e836704061d6cb0f80130e1e284425c8a4b2c5e05145668a7315b21b4441081e311b2235c44b91e12d21292e5398201157e5f3c06890031ff63fccadb92f09423081ca95475b830e2a1c54e89fb0eb6115c1e19515158527e61e18ac28eb727ec190c3c9158d061e1d18a870152080c0058205003a081c10080b50162292c52e8399072e1d6c5888321030e0a9420d89f90b2a424c2ae80f1092a3cec508813b0a125dfc9cb9036830f02a40058205003a081c20d89f90b2a438c2ae80f1092a3d2c508813b0a125dfc823818721d90c8610080a90016004c047933906423b541528f4b01e2438c3ed8ef29dab080479d80f121261f6cc298ed5212d3bcec2990f31dab13445564b119daa0a947794a118016007436189e493f32944508843d086e2c441dd8b3a8eb72a1c525875b13f2002c009808d011e1de417e8853002600640719000957b1eb48e78a5093f32a1c52589f901e21f5c4298f4893f30e8c1018201157a43e43ec90a521261f5cc2990e113f201fc12b50f98fb23d1255ec00b0026023c04687790fb2214c870475b8152002c0098201019e03b40758abd0f162dac047808d0eb61f648494b6b8fb2441255ec00b0026080455e808d31323cea55ec00b0026080455e82a51e76424c04782830a1e492255ec00b00263d2c871808f0506143c879885721d9297605a8a87080e297407680eb2156) (ReplayFast.packedGroup 6 0x2cc4972844b061a537258bc3bd162d2c7e1de8a1715322c5e2278b0388464d1c5894aef971e29a4581843b142e2a6422786d12a062c4c463919130ee594c0f28a23166205145774b13ae662de2581cae314d22c4c5118a37160611341458b17146e2c0c36b83a307620d6c5988407293221f454c87b914412c5eb1d950316f12c4e5718b8f14d2108c1e48a3716061134145846d127646444849877153203343dc9658962306d449d893d125a232414f987e86b7081c100835a961b1b5cb164b0788760b1a534c88314d12bbe101820704020f44bb9840706b70d6c09782b495cf195437b4ad98d9a490250bc1bf142d087e0a6821e95871184101820702d657e2558c6c12a492a4e227844b14fd2a1e36a864f0ddd083631d820c94fb1914c524a5d8162071a52bca230c762e3a50bc469238526d608683a3040a114c0a3818f117a46440f080d115de119c98a481d910e220c5c9420f841e207450b420f841e26d45894a5188da292e44396ac947b18443354a058d8a447203dc07b160e2c941dd8a0494631b3491f4a018b2a59fa4fdd7c90ffe5e8a4f7c4d527c9273e870884521cd272e22d843923852076500811913dd1d6e5048b5516121c1c005801d0e32207409f875b168126d60888a569067080c009801d040e05bcbcc81728eb7045458f46198db2004c00c937903e6119407145598882031a22fd8a71e7a42a412690968283002c00e86b30d7205021b7c70f002616649094331a506469a107c113022a28f2106c6d102924a920e8c1d120ca135c82f41d1898a132c8304121946202d4528408d8016006406187b5025501ee03d83a9074a282203dca01075e2c22016c2030016004c1038201003200b4046807b041a1fcc1b78463072e07440908361018606547d0808f0ef221347d541d1840601ec103846303a20dbc039808d005a2b0c107961f14025c141988ae701e622bc4a083071612108422683c908d90cc617e808c841f080c1038397028a0e6453e80d32736078c368882d162d07461b7820d0fe601ec046802d0016007410080190646156404583310186031c361845f0eb6640c0e88407041e04fc24a949283a306f4101820707320e5c39791c30c2a186436181bd0fe60744982959b31961ffc5c3475b8406002c00e82070ca204fc1078407073218441cb445f803a004c1b7808d0ab2022c22f816f05fa1c9a397c1bd088a470a393c01300323e2222fc07b041a08041018207072e4a2c230845e86633e741988fa08ab301ec106836f0016156492a87f3011a0a0c4e7456381aa034c53b455980f6080c103836f0016004c047961f041a0804945845faf9e117c069820100f60834101820725165f3c22f80d514ed117e7fb83311fe50dbe03d8203040e6124100808d040601ec143820d049200b4009836708be3e747cf8fa11e2a1cbc1988029042a237c47388eb11464bc41b78fa51f6648c499c8fa9097a565a22fc08d00f608341008203050e1fcc00580130032030c06381210d861de41008203050e1fcc10387db05fa0c1c3eb886b08be0e6423097cf106247f222fc5592672117c42490b288bf4ce4383845f15621fcc10099030ffe18442568b8e8ab32c343ff8b6688bf2d7426784c713763d12106c4630419083e005801901864f1c063420d841a01ec0468249005a1c1c101800b040a1c64103820100320d9c1cc8397041e030c7ce8f9f1d863e849a185af08be17642ea8f8d1f463e4439893fb11be239c475895125e212447d284bd2671117e016800b0032083410780c300f63e8442a8fa8841f080c03d8207073206f4383800b040a004c103801921ae106c2229290841b002c00c802d1f62030c063820d088a5b5a106c019001601ec009802d1f62030c0908a4b217e0834107845f2f9e401c2ac83bd306a2a0a2acca7d01a22b9a107c0190016004c0908a4b0402427485f8ef7040a081c20d81d120920cbc558420d8032002c00981211496080484e90bf1dee080c102820708c2587c20d81d120920cbc58483c9140101ee0468249005a1c1c101800b040a1c64103801906ce0f3c1eb807b0186031c0de820d041e205c85687272b22118420d81d120920a0413f90f51e9e1d34028823711da23c48f588a30ac643bc3ad920d200e199c2d785588eb70bf452e4727811a1c1c38c83cf041e205c106800b00320d9c01683d307ae01ec06382fd2f9e401c13f8f4f01de439c2cb97671525156607790e70502154487a98bf2199083e005801906ce00b404683cf07ae01ec06181bd088a118c8e1420d801600641b3802d011a0f3c1eb807b01861fccab4808d079e0f5c005801906ce00b41e9807b0186031c2ac8ab1079e0f5c39387f3037a092410083670ffe200c5c3820f0502118c8e181d1041a4ab481b909702f620cc8368391213d08362968203041a0ccc7979039208a014403f874d16ce08dc24a88ed2c0640f2107c3d7002626e203dc20f239e01ea2accac30ffe2b8a03dc7070e32205c7d887270eb6156403d827f1e291d6e1018f9f04023e74124800b003a0ccc7c6813f050209fc7d58f150e9a212c028807f046e3ea447685d726b63e8a393ca010ffe288a107c2031f3e08047ce82490e0e002c00e871902723e3401881870ab20ccc1078fb113de206c08c828104fe3eac78a874d00a208dc47688f123d6))) (q (ReplayFast.packedGroup 6 0x15fc04588572182066c31185ef0dee1b9c6c447f5807a02443cbc27f2182215c878925d06af21348804345807a017412795d509e643fc048808f0f2e09fc87e90c129a60d14823434da096065483d434589e6194c913405b8ea6016c56888ed12ae08dcb05926880030924830904b00024404ad6947506ae0d14860834d023709747a8400180661d2439184750ffa1fd442587ff109a266487890c103f60004857811b23d241ec0bd920b1ea14186a1b946d22020d3c42690c0a0bf4df487f90c104d6096484f803b25ba43f482385090a1e433c8748531109a4404a1b93f106ae0d14825834d00660a749d891e716f9411e42b90f0a07b2144878503984fe3d3642b90c09e974c348fe4f3d81e228bc7d993292095038693a80e0830b06140c0904b265241ea79cc6ad0a461a1a2a3c0a10a8e47da779c1bd0db6169498295749ddb196c2cc86ee9dbb15342a285c90d353b56015933a8ccb1a6c30186eb0cc9189601584db0c493566004800502e5355e01d93fe8f2f14d439582132d3e1e5a57bc88319ad1fbe36d87ee942f285c57b456788a2159a534c58b14d1280635d8a00972718ac8cb4b8f8dbe46b210fc453043d120e08c8482870f00cc1c34b87899e639a5bec71f26252de626a97748fdf05843f74b6b8d9a49125aec0392bed1cbe39792c6969b119c79c45f3887e17ca137c26f26611e060cb9422842f1cc410b44198e6a4a42208c4110831152e2a5878096631ce45be4b2188a2467a58fc4272fb10c9e216832686e711441b94b1b88a25a02118c45104612c5e1f7961296230704a144b0388ce5432580d68b2e312bde0df971295d3107cbc44ae3876e4efa56ec3b72d91045e1f7811695a71b3c5a64acb885e592a166c45105992b1636f98468f4b110c3d24a8b8db655ec43d4a8795162a1a55ac6db154b10e422e8a92950f298c35086a518ae1114c388a87003e19c434e86e32ad253c440388871ada3f3c22e8a930f861b6c23f8d7f01a6208491c4a93a53648ea543ca630d4a1a7c54398712b3e3162543ca871517298c35288872b3e53d46294a878d4a1a8462b8bd12c82221c6b64a638d3e1a8c6c386a518be19c433786730dca1b8c4438d732c822f5453180d31516355c9b788d9112e15e43dc923b150e11fa545d55d2c2e2a1e36d88212472362a531ccd714af595497f49cb840a081c7c541218f1653c200fc019003e473c54984450d8a2c02046c3a5061a5fc200fc9cb003e002c10282070032023417c80c314c6295c0908ec305fa2a1c21f84670835295e54589cb154a295c5224aa5811a0be400f888714c52a2e04682f90f5a1b0400f89cb14c60bf48f68a878402002c00c80c31f3a3b140168a8707c616e2543caa9145a2a745538aa53142108c352844b061a2c44b9a4a6380160064061820114c6026c58d8add01623e7417e820b15691c9e2c596be811b1c9c42f82012f9e02341248a8b150e2b14090852d0f5a158c7f9900313f2084cb4f86fa958b023454597cf0ac63e02545c00b00320c0c061408d811a272c1848a87840a080422187af058d272e00f800b040a081c00c8439139653d417f97cf158a0c140628121060e3b0c7c0841b151611bc2dc8ab515422a1c5374ac5a9ea10e43628b8528952b0e0598a0c957b162c78e4a93a9e20232543c58f141929a606a89d0948329040588ac480f710a4b0d401f80321adc03d8445293e007a530cacb2c89295e05880b3158e1ed459d412195a604824b9c5ad28e5061e32b964c80f7288ca4f808d00160074100802d14ae29844b9813900f60f947d0903b030e02c4c2180b51579298635b840710e21f64aa64a57a93e00b435b87150e1e007438c80192a06591436b852b0cae197441785ad10f6104c34d49738d6e002c1028013003210fc4b988710d2a1f6437a4a23a80e1f3c2a149cb837e272a506ca3101a246f21adc1d11725083e58481d11636221459041d188d6295c1ad81d1248601ec1f2820e83a3081c3838a5714c21c64327881506b60074005813b04020d8c2038a870746195425386290daa29a42118ae910fa21ec30687d51106288c5b3811303a22832543c7070016007438c820102765bba107c7070016007438c8817027246544fd820e94c3220c530835b14ae29a451183c915262a1ca3f82b4950f29a452b835b14c2288c1e48a93150e1b5421d8b1715c52a4e51187070016007438c881702722c848ca811113f64172543c44f08962a645618b3094c30d6c52b846b24860f9452b86d52c5a0d6c005801d040e080457b8a6102760d8c203887d0faa1bda530c7150e1e1c1c38c86b314c22a4c5434af78daa58b438a870f0e0e1c6440a83530d66169454385e11527166488f435b94ae0d6c53483a30cae1b54b168a9311062c0a574c883170d0d6e1ad8a5714d22a4c3838719102e195c36a842311062c841de846d127a2324bc28b87232a0434c4286af15ed2a4e51b8ae886b7295c32b86d514d2080c1ad840708766174ac18a9311062cc457183b1162f58ec57bd62d16f12b4e0588ad295172bdc0688a8a95d3113c225844d14ee52645744a579106295a107c20f20b92c4e417944894af540c52b4aef8b3e2e5a52bca69162629a45c78aef16422c5c54c8b1f080e0ef436b88c71196248425d8b5d1446295c0889755031d2d7659083bd2932) (q (ReplayFast.packedGroup 6 0x43c428e8857218209a4a02909f0aaa3ecc0a7907b030201644aa8ad4829f080c01880470202545c1c6823f035e053a2aac4a921e200c42a88545a76a22ea254c1050a0207e2137c10509de40f2114c2492389041601893752202213401893752202041484f941f0bae1822082d0c104de041413490ae820b4304018937522021824137827f1ea201443a684a9045200c40238efb034a175c90c94d321fa06e42aa85510a8a153408281011f66199483d821328a243749c888de895309bc0188efb04fe3d4427284d109c643c486e90e9034a175c2aa9219020a15142a6866484df09bc7a884a9215e1c8426887f48e4312a48578203045200c49ba9101008e1c843a285d72432129ca698d750dfe1c0433686b50ffa200c6bd90d91ab51d1601893750c124402254c03126ea44042548721834a1822254c03126ea44042548609909643c2254c4a904de3d4401880471df6175c90c84a70dfe1c8426884e321ba43a430484b88e4300c402385d729a643f490c826f1ea201443a682291df62f3c0dc85550aa215142a681051f66199410990dd11be4e44080907a837343a40dc91fc895309bc7a882290062004425490dd00d201b483d872121e215548fe472189ca06045e74555808e175c5ac921902760d2c2a8854d03b512a600880510e9a00a4114803126ea440439084d1179e426c87484a92012019483d8181272243c446f944516b112a62b887d521fd09be01881a1012908a6018824904524304254909f04b6093c7a8826f215d12a63a2941684530924018804704ba09641298f51213e42bc6ab8745283e04bc1144031806243040c2836590a643da1a6d8b720f500c60c290f7006201263a5906121b900c67a68efb06ca42bc13485551ea200c484f80490e8a50149ed80671f66053e075900880633d341b290af04d215547a8818521ee096c2548fb3069a471487f814f006213bc28085cfa1ba07e62b490e8829f061487b8f4d04d215547a8825b2096053c27188b921d223842a8957f2b9a4402018c365215e09a47a685551ea20d348e290ff030a43dc12d84a91f664c1c87e877d0e4a412c01881f9155e63344df88e1136e55fc10a87df22020c8c3a095ee869b061487b825b20963d34033806f00d6402486e907b09a203bc91e90e91142140447092e30699155601e8509034e4ffa254c365215e09a47a6904b20da440492e8f510952155491e80eb20f64024bb68ab28953061487b904b029e138c45c90e911c2173a0a7c4bd04d2134486e93492642468c0a7907a86cb061487b904b210e427c1278b7d1ea201442548007000a010c7d98365220255fc46f88eb046a03ac16480e320110d9625480431f66421c84f818521ee093c1b28b7d1ea23d348258efb0aaa03c491e90e916de41ea2aac18521ee1c944e144a996fa3d447a684a91f6641b488087410baa129c28085548953421c84f818521ee2df47a884a9108a4402254c18521ee3d343a085d509521544853d0e9213706e43954b7d9e9a14249754365a10e427c7a683651ea2238e13f909a86cb12f40c290f7049e08b47a6805109a2138c86e90e906ca001c00280432b723ecc2e788df11d608d416480e30e09173e7a6904b2afe084c88095cf21f90d967a68efb2b8643f41b2829d054a3ecc4dd85510dfe50ccb7b88c10b9e180c25c4365ab8643f40c290f7049e412c018822d01ce237c47188eb138e08d43ea90ff0e0a2df41b2852d0dfe129284dc4bd25d9421e0249421220241b60c29065908a43da830c74d0e9242bc87f806f208f09a48e24f4da1e20614568c85121ed2ab696990ae83d7038c0f598689177212c880436589da0d92446c85321811fd696990dc8e5703bc8044185830a40240c48f512c1e1f4c86e85038ae243fa0c4c185201201cc0758fb30a0647f20c2c18500ba019c7a890af031209f6278909e830b061484f827d09e23d422aac0f121d113c69f68fb301e20a8a13ec04904fa142cb8f4185830a4c348574185830a0a8e3ed90e883130a8c7a8824d00521cdc002806500d241ec86e95db21e2141c97792e3094e412c88085af02f603f44724185837243dc1518f51049a061414090c1031212f426584e121ba43c48c3944725de183c2f590ff209622ec83d4189837243dc1518f51030a0a048608189049a00a402880831142227c470941322021cac825937509e24374984809d0aa91cae0dc90f7030a0a0486082a31ea200a4028824d0312020c45088e1065e085439587d721f906260c4818321e24bbc8254345a4fe3eca0c2c1b921ee0614278834521b915562b48fb321fe51443e590fc868b06e487b85690fa643fa0c2c1b921ee0a8c7a8824d068a00a402887371df62ab40788fb3008602742aa84a7094a00842a485a90d3622348c390dd2612227c46f8083030a43c497785d520960d36abf9100868b1cdc26584e121ba13ec87842a380ba0a0c9e541b9868a3ecc02181b91ea2017415184bd09be0244878827f24ba0d5c86042a380ba010c127874d0e4a1dbc4df89bd11c223ac9fe90dd09e60244047827f218249449fb834c83730d147d9809d037243f41278725019e3be477e802909c656bcc5c89bf137a0b2447088eb01ce085415182a1289e15a4a2690dc868b0d140788f50868b017401e83450fea14248788ad113623d32568d0f1049e) (ReplayFast.packedGroup 6 0x1dec02e8755020903f60068f5101ae43c49fc907b0a26516402b8059030a42bc860839d06da359c18283c71c9d035e0068f5100b24f3486e803b00ae06148578031219e035c13d8097209644049ca894924b249a49ec85ee81af2154860405780b200347a88031219e12f402b90f10982277c86e4059801a016202bc4bd01ae427c39c80573152437202bc185215e009c860800d1ea2035c84f93f920f60db402b9459053a00ec25e8031219e12fc3a990e90fa25c7c87f8705047223b44e293ed25ba3ecc99b90fc81af009c86084bd0062433c04c90dd097e0a8a04cc031219e00d40c290af049600347a880630eb24afc99992c120f6412c880817d01fa16ec4724027801a4af47a8400d8062433c0c487d3004e00348608185215e014401890cf0fae43f404c80d704f61c1c39a909f220209342da92f30c4a1f8c4a48181054a23ac83d8fb3265209ba06bd0ff0fae43f43be8031219e1ca40c290af0e9e009c00690c100a200ac0fd84751df23bf404c827b213e093406b91010b6a4bcc31287e31292254c0c088eb11120b9411a82370fc2085416897e712465c8a06bc185215e0034860809904f6427c12690ff0fae43f43be8031219e1ca43a7805103f611d406b87df11121f6c4a48f1321d1035e1a982812c62206c2d785db1daa05e4a9883ea8133061485780270062433c3eb90fd0e52412c028894b049a09f2013c00d218243c4278909f05021f6c87487d321fe009c27d856921b9009e0c290af0e9e093401890cf0e6200ac0fd84750e661cd487e91011e2614c43be8949129a254c44489c705ca1e543fc8214801b061485780510062433c0158ef91dfa0944109909f0372003447688f123d6228c4ac9597010643c40bc818302fe412c83d8101257e224c86e910124d21cb4367925b25ee148c35385b1131d00360c290af04a2014401890cf005600344a4895324b22294acb808321e205e40bf80d720f64afc86e933f24d10036109909f0062433c015800d21ba009c83d92bf00da43c490e92f321d2440404c872921fa09dc1ac904b091a4fb42998fb2813300c4867925b0c1614c4299904b21fa63047d940278426427c0c290af04a200c486793f70e9e43fc3e590fd005e4fb47d9400d8426427c0c290af04a2014401890cf00563bec4d1945525e241ec1648367001a256c4529597004e020c878904b02f20114080889322021cb497b85af027e0d0c1aa809901af0614857825100a21f4c137409980ca07ac0b6400d830a42bc12892f106d20d9ca2a82c9134641ec109909f24d217ac00690fd0f961c14b3a9334801b1b3c0288031219e00ac0fd8ef91dfa1ca4c4a925b0b3e1a9c291800d126a22848f095970bf5003629186cf20f6080401890cf08ea3be477e859f09121a9c49a91e10bf6182c82580ff008a222c04c80d7001a4022109c185215e09440288031219e00ac77c8efd0e6206e4517904b0426228444f91eb11c223ac92c94152c1a57fc10a94130d4e0c94196825721d20b3c27b90dd28aa4bc4934828b06d6167c367852313410b3e14e8031219e5054296960d24b223ac0c290af0e6207ec23a8ef91dfa402413787cd21fa00bc150878d1f665bdc90e90dd0ea651549348889059e167c49b81ba81ff168c07f962284df42bc87f87052815095e01890cf282a14b40788f131f6643f401f8ed90e55084e0c290af00a200c486781b9145e412c12883a3005601ccacb94a5010643c483d817902024afc86e87db21d247f479e800b10664d6c2f5895724d106e601890cf0313135c1514027898a009a0c2c7db1e964c348048061030a4c8c86e41858ae2053e9be90fe806300c40c290f6820b140c804405985063d42018c14f1ea200c41098b5d00b2095c85740598312053c7a881050a1243c42f7907b00b2256c47982130372427c25e90dd0062093c98c92cd109643041b3910103420d4c1f34257831243740a78f51020a1414874937d0ad243fa02cc213029e3d44082850921e212f40c490dd0e9600c402c8b5d20f5084e0a787971ea106e6082814f1ea200c40dc91010bba4ed4ab28359286e4634045813c837304140a78f510a1218220c4c14f1ea2583c279810521ed053e0a7818921ed053e018810503724ed4880814f0a0218220dcc213029f43a40dc90af01de4024033814e8427041425e80310a0215442a790f11f6643f4109909f04b651440bc8181071a41ea109c54d0aa204142808497092a06e485780730062011c0a7826f002201ac0d889e5027506e608284bd00621d3412a82570372228444f88e124b20d5c24a83450a0213b42a8854f21e243747d990fd00b2084c83d8781213d0d160828357092e095c01890a7068a427a1abc10500624ed4880884b21e2175c280943121d2426c84f41b980a2095408284bd00e600c41ab909f0052020c0bc81b90a0243c40c0907b0a8a0e360808047092a15442a689e524990d5e8438256868b09cca0b4257820a12f401890c104ae427c1c683451f660af4ab28356871b00c444f88eb2632213483d910102024ed4ab2918d2b8d0d1601284bd01e2565c874850121e109be1339416829f00c40238efb029e097412d90c1280a427a0a7c105029e43fc17490472182215c878850121d203bc80480f10689053e13790dd0e9601cc08284bd0ed200c40238efb0952)))) (q (q (ReplayFast.packedGroup 6 0x8e3608872801b5304a9c88768003003487b888d001a43dc01890cf000213747a884d911c643c2000c00d21ee223400680270062008c017851921d2433c7a8802b000243dc0248053137e27048f588a32bf6630c965852d21fa3ecc02791fc80a700340188049219e000496d90f6805f00c48678001001a43dc01790dd0e964d1400690f700463d4401890cf317e00acafd86a7005e4374029800100ae020c3a587231df23bf43b789bd24b25724291859f0d9e24d48f094e1108a05ecab74057801a43dc01790dd0e9600c486780011146015a017c02709ea00ba02dd8ef03e500be878800d15a1008e0008031219e003487b872300b643f401790e90a6201843b789ef24a626fc4de8023006600d47d991eb11d6412c84f82bd0916559413a93d722022d741a785b520f64304878931903464f4c8574061801a43dc3a68749029e42ba02dc05b0f9e43fa02dc031219e4b7484f8001001a43dc3a4802f21d2494c7d992c30ada4022017c027001a018487b4001800243f402d802f1ea10186287903c80b701848578249001a43dc77d825d04b6430402d909e805f000487e8027005e43fc00690f7207a13f428785ce80c3003403090f6805f003487b802f215e018612a824f01263d42017c249001a43dc77d806f00b64df484f825b1ea10006013800d21ee00048578255049e094c7a8909f218240f401d81a709fa143c4d890dd21d215ac8044001804e003487b8001213e096c7a8903d26fa13f428780d68003009c03782490062433c00690f70e463bec03091c521fe1df4a0280411f6600bc29b894d129e25444e388b726261e5414e800101ce4372037c00d21ee430482f811a80c3092400690f71df6003c002806700c201bc8048f5121ba09748609403012e0ac43b08502812f500c1118227067a1bfc38082df04820a6c1c0405b8e7e0afc9a08225000e00141a4833d048a0b7c384829b070208fa027c031219e003487b8723009e62f476c9427213e00fc935904a804f00c486780271ea20414880809723d6040487e802f1f66016c00690f70492097412d90c1056e427a02dc031219e025c8f5810121fa00bc7d980fd21ba016c04c800d21ee009c7a8802b2bf614b4391876f137a23ac3ea8853218203fc027826906060bf4137817dadee49fa082c00d20c904063ec805a813300340be90f680b7003487b8031219e009c7a8802b012e47acafd852d11c243a429993b11f6643f404c8853108a43048808101213e57fc02d829d10ce21a4082417d8e9a2ab2082d1fd2d620322080c3510589026600690f70492026207ec00d21ee00c486780271ea2025c8f598bf0b5e1d2c07e90af04aa100487892db0e96014c4de89c124b2228cae494270bd605e433440fd801a43dc44680fd21fe07e413487d901ff15fc00690f70062433c0138f510056025c8f595fb0a5a238487e852f005e3ecc4229101056e427c12d95ff053a51c406494f11af503f613480271ea2470480480ef0faa43a204cc25b2bea427a04bc0271ea2003487b8efb11da0264124825d04aa096c86090af213e4b4c86e80e721fe08a404b800f000a5304a01942b0701039e77d857120120b9c033934f2809013e028804f215e4d2483d4099937e00c4867800d21ee214c860804925b5025e00690f705920ba49e190ae8093003402490f680b747ac47094152c1a57fc29685af053a4b52013c00d21ee40f400690f7111a009c857826b25d9009e013909f001a43dc02d82532182025c88092eb0c11016e02d90fd004e024e96e909e80b7009c84f805b21ba09d488c405b8062433c00690f70e9a1c8c3b789bf23d600bc7d989bd11d651549fe80d52011009e00690f7207a009c02d92ed2181016e0068364804f003487b802721ba016c476827f2072430487893190699016e00690f7049e00c4867803511c2039c391821523d65834afd874d03f601cc23a805b21fa4ec43c885370ff6168418888b30375016e00690f7049e1d3401890cf0e461f3c3ec90ff21d257ac02a8fb32586402202cc19d29f5009e01890cf001a43dc127874d00e63be477e802700b249a4a0e86cf006a1c8c8f588e12bf6583407385230d4e167c24788b30d0d0166127874d273d015e4e092da804f00c48678035001a43dc12785d2801b00347a88059004e412c02b81a1012a00347a88027209600e402b81a11362402428884ff21d215ac86e4057804e412c049909f00ae00347a88185215e00c486790c1049603f4878809909fe437496b805b20f50266049909f030a42bc860824b004e412c02b8059001a3d4498f809881fb024c84f8185215e4304125800d1ea2009c825803900ae016428992c50133502483d4027830a42bc049909f00ae01640068f510062433c01390c104964fa4878851301321f4c3ed80d7a1ba07e487f4027830a42bc049909f00ae01640068f510062433c01390f124ce252492c80d70a2213fc87490dd0ad649a480485eb0bde15a402e819b21fe4f64930935302de0bac003838903da5a6206bc0570126427c01890cf004e43c4933894d138e25442db810d004e43c40c290af0126427c01890cf0e62015c0fd84750fb61f4c3eb90e921fe43f437b86e70e9e14c43be8e9713321e542f2809b0fbe217cb18409380b200347a8873900764f3486e80d721e2144c07e81a70126) (q (ReplayFast.packedGroup 6 0x11e42c2857486ab1b440db847b08f218c4b43835486b706dc23d84790d0e23740f243598da261dc31d88d723c20baa1abc1b708f611e4368863b125e0d564c682ea86a31ad4901434f905a188a1a4c52702590d16a35893285d30ba4c7d433da91e232a174c1b70c52195432d8661067a286c50c86d1043e281c1748a25065b1aa419642e98da206dc23d8477069217dc4c682e90d560d144f8434990424ac219ec65b0caa18a423a847b0692260419e86d105d6265446e9877069e0d445118353148e1aac08985be86a71b44175899511ba111410084492c490d461a786550cb60d244c0833d0c521b44175899511ba61dc5118b42869f195432d834913020cf431486d1069a1a741a88b890d5a0d3c5b643518d3a06dc23d84792d0e1a9c5bd834f8b264cb21a6c6d105d6265446e81b7058a0fecb12433d8c5211d423d8b7f067a2e441a5c7fd0d5216f219ec33d0d4e1aac5b8959f14bd0d2632d86550c5223544c6834b0cde0bac5bf86a90d560d245c8434b8cb61954369898d11aa18a40db82eb16fe0cb45c8833d131223445118b492ec60d269208a5f16560d16222834388c6080219ec62908ea11ec2df810d0226552c52f432d88ea11ec23c885b0ffa0c96a47893485d711ec23b81490bf10ba623c847b2d0e289435b898108ea16f43f9880327aa280a172c07d077e064a16fc43324490b462e186710b8d0b3e3b18bc8858f1144a8342c588f211ec49742bf892a197c35d81292aaa03849c085a90b4e050405d82070ee2147a15bc52303ce235446c896b115e225c29d80f5098a15d2017c3b1076e0eac5fe4019803200ba15ac6bd045104ee01f97c10275058e36c816303e50a8e42f83230ffe09f640c90be84f702d414596e7159509de222985a84df1abc4ec400b88ba10e4360800a84bb026c71c42578882076a122c24504ae2e8c08c8c1c84af044408a8caa848b321c5ff81131c6908e60cf839107cd002e0058a92846b002c552422980162ad2113c00b1515084e0059328841f002c82a420780164cba102c00b243d080e005957a8403002c9e841fb80163f620fcc00b29b107b6005916083d7002c89041d1801661aa0ddc00b2d1106e60059090835f002cb3041638016058a0abc00b02ad06260058b72830b002c0d7418380163f820bfc00b1fb5059600587c0829f002c0b2412d801604b20a1c00b1f9d05060058fc08257002c7df411b80163ef205cc00b0171041600589a48203002c79a40ff8016050a07ec00b0e350086005802081cf4bf443740e194021a5c8fd40d78b9a19a2062c6d92ab5026635c86f0812f03447c040938d6619a2047c7d729e1020e105833a80a727e47c0404f83324722017caed1f4500b610596a880570ee4b1d401f816e5c3cad5401da6d2075200ccac115da432a009c6b31dd9002e00e830505fe007c38a870f0e0e080c00587190032004c8a58053005a00bc061804f00562904bbd95f080573b0c015846f0b71013e016820314e629dc513804f14fd00be017801c80a70c1418382ff15722a845378a9d051610bc068885b005a2a9c1b988c72ca200bc516404f816208bc7cf4013802600644318f88803b007cbb3801d169e007c40e404988763d9200ec053003e1b845aa835b0d724cb400f805316aa020c370835b0d7206f41018013003a1c6410080190b2e1f6c2cc80490dd6013c993845f0d36173455c85ad06060a1c32b802d28960d2c1f240838dc20d6c35c87150e1e1c1c38c98ed1532113c37b86f30afe165c3ed836f0b321b1c5b3911f01a66184b13406f8db228dcb4c40578b2e1bd2029c88300a6007c383800b0026007438c8a0900ae06f435c80830c52023c541806f168227943ad843d0f8a205415a87fd13723d3c03e89b515520f3c592408f8106015c35c86d90dea1b6435c81bd003a1c642cb80490c32013c34d86070b9a16b2041d36700af014c02b87fd168201bcc7d8a090016004c0478b3500fe192c7a3406f94121c3c00580130cb6193c0478b35168e12e403f84ad1e85015e52280531412007c38387190106024c0378b0d1676015c05988151f5218ec3258b47166a166495d4093948a2824383800b003a1c6440b8b0902720444824408380160064a8180c480df2914102820100de02c40598ac7167610ec3d882c680df2824383800b00261c647d888150cb6023c59a807f1e29014e00f870f0e0e002c0098719040e080400c80532aa20744522806f0106024c32e86610cae20542538b3509720d7421d80c3158e02c47e88fdd097e3f5a049c6f70107014c00f955103a201bc5228205040215fc2cb87d9167604ac29180b328e22c1c563406f8fe61c3c38c82010ffa2d049f3812f2d3a19741e885e5168e2c9441788231e990186068900680a7220c02987070e32007c40b800b0026006458487ff00c219743308b41094e2cd451b950301c6158c59d8487204901863838719003e205c58487ff26ce018438780130032015c2cb86f101c2439c8fc90070ad6436a030c6b50d72015e0958b3b31f22912029c7070e32007c40b963913f6014c83986b50d72050409581d1041e29145a08b3b023202cc7cb4053a9321c3c38c86571625013e35c800b003246042ac91c88093002c009801d0032165caab4031a5b2528a017c1bd086e272a015d8150b71009e9ee80450bc9) (ReplayFast.packedGroup 6 0x180e1a58a6a8a6f0cf42ee85cf0b6a195c314847508f2258c4b784e90a7602a4059946713e10cf62ee80570b9e16d432b864f0c520ba423a847916b6283c5af86a70a062da419e834b149a261429b94668a071a9c2e785b50c5211d423d8479280e631c3c587f30a05177617480570b1216145ad40578d6a1b5402b45db8d56173c2da86570c5211d423d85bf0b7a044c3f998c714490d2e23a847b0695173e1b582e9166e16242e745d7906216f22e7c36b0b9e2a142da85d3a5ce1844a2445cf86d6172627384fb946e2bc2273c45509f50d1623d847708f2139c06986d307f60d122dac36b05d2170c59b964516ae17245429503167a4d9c92186ad0b1a16d22e4c36b05d2170c59b847716ca16e4505864b21a516d62e385b51485171e23a847931b5170e37b85bb8faa150a292c52501f916d622984e68a6f25bc054853a871b11ec23b838c86d7540c1b585b505d211dc29b8589151a16e406687d521a1169e2d381e48b734e74a238ac48b6b0dac174950316b516c621f8342825b04b4010849f0bc116a60a696530b4f48a42fc44b996fe162425c45378b1214da27ac043233112e6367847b08ee11e431c84e912ba274c4c585752c0a17e21b9c4b3242a1bfc00284a486d712e4174836b31da13d41b9436b89724d9c36b955d05d20daa2b1c4b3292e158a1b5c5a706e60dac2c684e714510dce1b98a4c8a9b139c54d4537889e139a27ac6d9097263b437986b711060dac53544e781a60da225cc4f510be1b5caae862909ce12e432e836b08461abc174847508f62d7c29b8af52c361134465963b130621242de44b989ce13d436b955d09720ba4334924f0a99169e226844f14f1153635782e906d6283c57a8b0f089a13fa273c4f5293e1b5caae854d097218a4174847914be293451c8a33089a0a2c27389f10a0228a406687b90b021b3c2d1c0d51225139e2a684f5293e28cc1748a4d0c5211d423d847708f2197452c86a70b1a02d429d896d12c2260c27388450b7913d62a684f505d2220c1b58b688b430b14a1a436b8b1a0daa2b1c7c31475156623492e72d1601ba274c47508ee01fc274454d897214b42a6854f8d7206f436b82e9265a153c2ac87c30fa212cc2b185d70b9255b498d456388ea11dc8aa884522a1156635c81bd0dae28ec43e840708c646040ed871122c617322a7c1bd0bb2172c98d9181285e4a7a2a6c2e9097219a4aa884f30ab20ba425c86692aa21b5c314955d09e615344418b888a9b11d423d84790d4e220c5c88b051646200c06a85bd15a6144e4e9897e89e71ae499681bd0dae55a4a7891cf2b1e1cec3ce87cd0a9606ec51d44b98a5a0ba432b864f0972283c2c6888306d628942a289f08973193c32b862905d21534279836b097216345af44f385d22934441858d09e6144ca4f80b514651536314864f0a5a195c2a2854d0a9e0ba423a84770792156403f858d09d2259c46295492ea515664418b688a9f195c32785450d7206f436a82e908ea11dca19854f285e1a6c301860522ae20c48aa454f8d7206f436a955d08ea11dc0668a3b0c1a18148aa869b08ea11dc2a580e522a640844308a9b01a22c122a6c52d0cae193c2a286b9037a1b541748819087a55dc2a6854f014250bc51d91f10aab1c04295454f88ea11dc34d86030fce18148ab88150e6a20e48a8454d8c9e14b432b8545239620622a2c6b9037a1b54ab494f10e761e741018a3b0f86050c09587e70a9614acbef8a048a734fcc2df453785d22da4a4f8ace8a2701fc23a847701f613a44b088ac8a0714e400d85bc8a031b44175922930ed13fe21183bb268e4f8a27dc0d906d113de209840d04010d6e0a3835a89e713cc53544f5910629aa279cb8909722892278c14b15d112a635c84412316084c8c042e98b320ba2244c49b2b350ba617486f686e716141b542e9891218a432a865b0cc212a4174847b06e6289450c89f508d2080421f8a0309db200c5cb437386e6108c174847b08ee12e45c48a8f16fe1adc36b8469040221ec3d2843f10422b5c58a80b10222071c463898b0d9e17da25cc47508f61aac08998d72ec512a624486610cb61954314837305d211ec23b84a914522a444fa8a9b079211141a18201150211240a588230bfa26544a2892b08da0fbc57144a988ea031452c89f114d60f242348201083a10fc51f8803022a0b444c489451136123ea72846c891b0c5c1e8952a8913220c1b944018d621aac5c4438d858a26342fc43738b320dcc37b433d8d6211d423d833c86e716641b9838d148e11d423d86290caa196c3308b491686282c35581130b7e262446288d115ba58cc45f8b2716ae10741a1438d85d216641b980c515090dce36b82e908ea11ec23b8a23294620841b9932d103e1bdc34e86b914b218a432a8a2914be628c0a285fd131629ac3fe897f0b790dce1b994a310421b5c174932d103e1bdc35a86290caa0e340a292e7151e2a341c498b313110e3623d8477071a0e245b68b7f0bfa26344648262871b11ec23b897f1312262c46885fd04c62dc21c4c6b108ea11ec3fe85bc86e7528c4108a230dae0ba423a847b08ee2a6cc51932d103e1bdc0a2869d171218a432a8661172228942fe8113131a0dbe4c085be867b1ff419e963286db1114100436b88ea11e4b9986af29090da623b84790da64844b3d436588ee))) (q (q (ReplayFast.packedGroup 6 0x25fc4c4898b113617e42fb837106710da623a847b08f21a7c29c41e583ca27c402b8a1f06d21a8450986a32b3e28921b4c057143e0da44408a2486d3015c50f847708f60da44109821132a24ac4c6898108ea0494a78956913ea1fcc3f285bd1432493c501919d140e20ac0a1450188ee11e42b984ef92ea1ba21b4c057143e5124b0b89f513fa0bae22a80d50b160da20f2c1e5028a052417592e714510bae0f2814905d613bc443814525ce2a12277c14502924b9c28041e585d607942da85cf09de140409285cf0b6a140452b8881171114063018a9b0d461402301c43712e214043508a8c89df079417585cf0b6a13ba2dccb1706f113be27786c92b3a53c4ab4844508ea567c93c8ee51dc20e343ec86e5218913be44386c908ea11dc5428b5710b61a8c1c68ee71dc23bbc27785b88bbb2a6c52b8b568b9f16d452c85cf0bb7221c52345cf94521b7c2e4888114d5172635e82348b8f1b7c00545b588ee11ec36485b50bf10bae02b836f152a1b440a482eb0b6b265446e80d303c5168608d931a8a9f10dc22d81fa8a6f2cdc5ad94f516d10ba602b8583152907960f282e900ae299434f86c903ca28a423a847b08ee51244109821131a47844c089ab0b7e1ba408a8a3f069629ac21f8279065b160c52942e985d20cb4354836f0a03015c54a86c908f611dc2c585010dd229e44d3961713162084c10450188ee11e42c580d509f71ba44ba8574880311a436f970131550dbe06687b92892208423d847708f21b3c2fb8991112e5c142be436b80ae0d564418b50865b0cb454d4353828a4b9a196c057172a1a7c23a847b08ee51244109821131a26444ca8981121e24ac2df85bd021a04543f98b23065a221c5ab434d845e0dea196c0cd0f72512441084692a2a2e344318abb16662c6c58242e985d21a7c364847508f655a409287f30b7a26044d486e90b06567c54642e980ae049454a41e580ae11ec23c81b70a021b440a482eb06aa26548f088dd03ca0fec49a869f0d4e29945a88b9516ea10dc4b84057865a10042d7805705d20d341a98a5f09f60daa00dc47508f611e400d435386de0d4c2d0832c89f75334334436f869a1004174862906d618b49b38a4c86d70d3402b936714bd0d36200805705d20d345b08643069a13ec20086ab08ea11ec1b7836a89f70cb420080570226046450d953f16310dae1b5834d00ae0cb42a187b906a625dc23b84790aee1b4c067939d15210dae1a68057065a288c5c885430f7206d41a9840108f611dc23c968712ee15ca1a6c36b09f61b4420086ab036a0cb423a847b08ee288ca5188210bee12e44c6885b13020d3451285bf2a7e046459144fb8c5e10021b5c40105d213ec544862f06d513ee2008353065a18b42d0436b865a590c067840108ee0d4c23c98a3028a561a1a9c57f06a61a74996435380ae0ba41a98b610afe1bdc314832d1446528c9968b6910421ae442d8a4d036a1b3c25c43538afe4cb435c86b506a61adc2bf86f70c520cb41b586cf0b022deca51885b104212e21b5c0570b022dc21a9c1b50b02294a196c36b06a62a141968b572a9a15fc2e4435386d60cb45ab954d0afe100402b8b4905d22cdc316847708f24b9c9ce8145019e561a196c36b06a6282c20082e90b5e11dc42f832d036a06dc5238a852aa216e4585880510323c3a196c4010d52216c1b5805716920ba459b862d065a2a1497381450d9e0e32196c40100ae0dac5a482e9166e18b4368832c86a70dac02b8b4906a6291c0da84010d56044c23a82e9166e18b423d85bf12fe11e427d8b5710b61b3c49844fb80ae100417481790b5e19a4b22435389f6100402b836b16920ba459b862d08ea11ec23b8353150a11a4973872f028a2d5c35485bf12fe262c36785f889f71ae4200836b021a04543e28b0a86a7100402b836b16920ba459b862d06aa0d4c5ab440186d6100402b84fb148e2d0c29b95030a9d14de200836b09f64d9c52345038cba4d9a27dc1b506d610045a182e9166e16242818a85068a13ec3588a0b24f62d5a281c36b05d2100459b858900ae2d24367847b08ee11e4973939d028a033c2ba897923c218dc2fc44fb80ae0dac2008b490da20ba459b863905d6265446e962508aa13ea200c50308021acc36b86f50de618a42bf94a31042150c3dc8a2300ae16d429b8b908b6b15fc02b85b514be1ac4a8185c716e116d62bf85a1a94620842a1853d8f7214de23d847708f21b3c2b995850bed12e623d84770b41100651194a31042140c52c840108ba06d425c953f162a2e2442d82e916be015c5bf847b08ee206431b87ff0a6e2a3c36885a08a6f015c5bf82e916be18dc36b84770b7252648b58b292e520eac89d44b994462e2442d850314b2100422e86d705d22d7c02b8b7f14320d5c25c8a8e8a07015c1748503299a19a49b34503a6ce1ae499684e98dd61ae49c49467037a150c2a385cc8713115cabc433d88ae54ea00dc6a70a76006c2df40578b9e16d432b864f0c5211d402b85dd067a0e245b68a1309d2257c4c0834b16f6176c8f998c714a64e243f9810d05a10e2619e85dd0b9e16d432b864f0c5211d423c8389143213a44af896b0a062964a3380a90a7614f4356878b280e2e22281c47508f202cc357853a871317742e785b50c5211d423d85030d4e14dc4c285bf021a522c30183890bb5) (ReplayFast.packedGroup 6 0x1afc2d2869b0912053c00380a503d9122636d924a86e353bc50f436f80ae05a404d436987762b3215ad20f0af905a60b4801b110218fc319888714d6296452f82b5148d0d160a69653245218020b4c01b110205a41a281f103ca2d941b286cb003605a40db91cf29e2155c3c595690fe602a4aa5810d08ea11ec23c8ee50dc61b9c4989419218a25fc2a98b6d08ea11ec34f85c4817f02ec05f8020868b18fc5c44169803622041b4816929de0b3e3198b9082d30da431482cf2aea126c0b4815f02aa00842d286bf037a1b6c34d80a12ac50b3e1b486472aea0df43a0812916d228141a2968c82d355d409486db25a252bc16781aa829f1afc0b4814f023612221b4c649144a18cc1ad8a1a83cb19240f243658c7e2a3a175c63f168507c631981f0857f165415f41f18c7e2dfa0f6c6dd0b4a1afc0de81f125f24cf40a741e58c7e2862090c09b1639006e090801b00ae07940f68b951716015c362822916a21b6c222847508f625c4c71835b2aba150456f956924862e0c21087f3165a16f41d88989128a29420f6c1ed003604840f2888706ca1b6c1ad85dd2aba0bac5824365910e07b400d812103ca1b6c1b28b8916ae1a7c91d87b9064b1b2c192436583da1b6c443812108ea11ec3629569045204943f98b43150a557434f85bd15e25c544bf435ba9e255a43ce810106971f0c81a43459de604a4502432d8c4e1944a2342398dba50ec22d91cf2a96084c0f941ed803604840f28b910242111400d8125152206dc2c583450d4225c45b841e580ae07944408b8a83cb220402b83550db6216c02b847708f21174aae923b24862bfc3dc8b2d08a203540f281ed17060d2c4bf89d30afa15dc3698585152a2dd4b8091dc83db015c52b9641152a287c369835a83cb015c23b84790cde1aa42be8b8312fa295cb2088dd152a490450f412180ae29942ed805714ca1b2c00d8a5f08ea11ec23b84790db648ec090845d0f7221ec4408829104a29ac0a18439001617244368a5314b21fcc2c185bd0a2615ca090c05714ca1a74351823514d5006e00d81e50242291c1968a292df6290c22d952f08ee07b45358439250a0f7c411800125ce08e425a90d283db006c1968a2903da015c53286c908ee216c9739449028a12d4773838c865b06dc00d8121148e07b402b8a650d9211ec23b83651042608425c91e110b626ac53586e929ea0cb21b2c01b0242291c22e81ed00ae299436488790f720c962c5850083db006c02b8a650d4629ac3508a53024253d452341218036015c4438a64803707940f6832500360484a7785408243015c5ba847b08ee04844e9898b0d9e0d942fc80cf01a603540a28a95271a2bfa090c6c508ea11e44b4897f06de0da4090436f80ae11d423d810d025216fc5c1401b83ca07b4192801b2a961b2423a847b021a04a42a084fb16d90dae4d48602803707940f686c9064a11d423d847708f2163c350954b021a04a409391cf015214ec00d896912da25bc58a898b12320fcc1ff98212ad21fcc41e8338864b1824192836b0b9e221459e858f06de06dc542860b104214f4066436f8d92216c16285d686d70c941b5860886d3015c05480b503ba110456f4325864a18242e7805708ea11e4c5580a906d22dd41b785850a750dbe02b96410a9a2e0a1b4c8810c110c963048369024e04a402b837106de2a540db86d106490dc60948127021a173c36483710b6a11d423d84770b7e25fc4c598211042182e442944915090da60938129021a182442d80570c162dd45b686c906d206dc97f8a8c8c17049c094810d0b9e015c23a847b11022e0c58e85bf100a260c4f394f3060a2b7a304c05708ea11ec5bd8b950b1e1b243508609021a04a45c4934b0b7d182602b8b950d421b242c7847508f2182437489a912d614ec05a8ae508820752304c057172a1a84364858f08ea11e405489ff0a75175e4d486e88b9f015c35186ad16e9150602b854117061a9c5ba45b5910a2d0a2a6c96d13060d2a2a0c69f0d422db2090c1210a810c9602b8b83064a2c721b8c1b7110a16d20f6c1e52b3e0dc436481ed0b9e15340db847908f61a8c42d892f1352590444286e90afe164415f8b368a9b173c0ef81ed2c820dc45ab844f0b1615322e7c1ed0bae173c54d45d783da59041b885cf110a2a122e7d6d90c12558a0f6c3710d92173c0f686c30bae2a3cb6c88851686476c304c0bb02ae4b9a2ebc3710d92173c0f686c90d864f24b6c88850d4611d423b85d7064a20147708eef1dce3bd43a0943e8baf11d423d8b0b2712043427dc5bf0b164d2a0f6ca9b17124f248c696d916462b9427d8b330bae2d5c1d29735127611a40f6890912422c8458245d7adb21a7c361847508f611dc23c938923b6043405d85bf02ae162c4bf938713a6033c2ba44fb8d3e11dc23c958b019e162c27d45cf86e2173c2eb8b888b5311ec23b85a88baf1a7c0db86c90bae0fec3019737134d180e2c586e88baf1a7c364847508f611e425c893112fe175a2e7c1b70d921b0c42d86a3071a05349e4885b110a16d421b945f27122ca408683688b6b2d0c1928b0a86e3015c1b88b948a7311940c281ee86e3015c1b886d106de2a521b8c0570d860dc41aa432590b611d423d84790d522014192437180ae11d423d8477086e59048d2945f23022e0c58e8b2d021a10ac402830d05a2)) (q (ReplayFast.packedGroup 6 0x2dc215ac01f0c660ad2162d703046b007c11a8359171218fc2c58488846b007c44080a1046a1efc91d86db0d1211ac00f82cf091215fc2c18587058a14dc3cf9656846b007c440801f06ca160c162858705d6028422e82270d9611ac23a8b910a6e125424787b90f8e2c1402b8a9b1dca08d202bc01f0d9611dc23c8056891f0bac050845d044e2e4400f83650dce1b2c066820f153616a4599436585d6028422e8227003e1b2c00d86a5036a11ec23c83650a021ba43dc89a708fe24c4410885b056a2e421b2c01f05d6028422e822711020b3a175c0a1003e1c0c37f870105d61b9c440864906ca104c1678a250db65704aae8a9b09ce2c12209c43903710d9600f82eb0c7e1b9c05081f103ca58f436d955d06ca139c57c42eb85d6104c244c01f0d96006c352847b08ee22042448a9b09ce1ba458289a72c2e55744c588210db660845c84489803e1b2c00d86a5019a1ee4280441385d6028400d801f0d4a1e9ca98868924761ee41b8c6cb0a010d66440801e85d7162c00f42c5803e22045bd411b8f4e623a050c01f058a0d644408b570d96028443e80cd10f25c0c36d8a8510422d2431982b5023615fc2c18b27167a060c7af8ab081430d6400f888116ae006c3e187bf01421af4080834514ce2ac43c58ac928f22cf2050c01f06b21ee44408b5716860bac00f86cb00361a9405085011616160c21f897116790d66443801e868b1af4080886a858b007c4438407003e22045ab846908ce2a14578801f12e22cf42c184e6856b006c00f86a508f611dc8f29820846b006c0da801f0d4a0b144c69449104211ec23b8488824347e425a80692c21046e00f86c908f611dc1a24057a6de036415a401f80ae007c5c1811b171618bc02b801f17060484050c01b08f613b200fc05701422e5435e82350fe60d6454a84690dbe015c0508b95316a2d4400d87a510d621f456f878b0f5a1f1c5ba801f15fd0d6602b823502362e2c3688359165a211c2d4435980ae046c5c580a1172a1af411a87f3316a2d441ac8a1f06e2123a11ac05701422e5435e811b1716006c23d84770d9e104c5a88439046a1b7c9278a95163a126c596945f143e052431d8111078617e4b42818e893711ec23b8823029a478c8ce441380ae02845ca86bd02362e2c1b88413165a208c9278b1d061a5ffc54a9449019a1c443ae81010f9e21aa244c3530c01104e02b80a1172a0dc435e8413163a122450f848f80ae046c5c586cf08ee11e4247919113a65c9c54a8159019a58443dc80cf0af9123e49d805701422e54b7d8a95089e299cb158ade8913006c211805702362e2c1ac863b02222a5424489151276123a244c6cf08f611dc23c89d3131617e40a296110bee033c41096770af9104e02b80a1249e2e521b8c057077a0ec41e48b1d165a17cc50f436f88c6209c43f411b82361b6c02b887b2922101c22e846716a22bfc1b887bf06dd0dc602b80a1172a21bc3608b7510da006c02b80a1172a1e2c00f8a9715bd0dbe02b836f1706006c08d86db10f611745a89243165a52440508b950fe63d8c58e87c302550dbe02b811b0db621ec2098407292202845ca85a50d7a568c3e181b886ab06fc34d411b80ae20b4596882901422e541aa8b8306de1efc101811b163a10fc09587a710d9046e00d86ab08520c3440183ab0232534408d436f80ae0d545c180570db602845ca923b16a220b459688251052006c43e840702865c0c43682030fe6203c7b18b1c86ab2094414805701422e5435e814310d60404196c7bf2e0507b6b3a85a50dbe58441968620826b20b45a640a180ae0d5400d86b110b6015c0508b8b03da287c1ab8a950d9e0d4c09a41ed80ae02845c5836f03da2cb21b7c05701422e2cb7d8a9510b611e423d801b036a1ac4368892f11aa24c446380572ae6599456f82f715fd04d600d86b110b606d409a883b071907b641181ed152a1b440a6813483db4b9c0a286cf026b006c358885b036a11ec23b84793139046e00d847508f604642e240a18db6006c358885b036a015c23d84790142287cb1e8a952aba046c57f40a180ae02843ff81208143006c21880570142246409a9243163a2cb40b4c111078646ca09ac0570135046e9b786d326f5028600d86b100ae232c9f181208037015c00d816902362e0c322862f143e2e2c36d80a1172a1ff409a8b5108ba214491d952f0fa6206487a413582d2015c0f680a18036028441d80008143015c0b4801b02362e0c3228a1f14ca552c08e959d239e18bc5c586c506de11143218b63037a11d423b8825149e430c25886130142008208dc16900ae299400d811b171618ec50f964116a207b402b816914ca006c08d8b8b0c760dc208dc05702d2299408d964116a204d40f6c883172904d602b816914ca53bc08dd24300ae05a40f68a95036e006c50f864b16c61b6c53281bd0d7e169434d8629165a114c0a383b7023610dc114845d172a216c244810d026a2c7418687ff08560ce448a8921125a5c8c144882108360abc30e84b1240d12260b4805724ee299208dc16900ae29945a8811b1106552c5ca411b80ae05a450f81ed152a2cb41db81470036192c5b186db14ca06f435f85a50d3618a423a8477026a0f94244811b096242ca244c6db001e14a490292cf2106126410141ed82d2015c00d8a1f0c962d8c36d8a65037a) (ReplayFast.packedGroup 6 0xb60988479005a220470c8d3701a21174072857307be0f546c48e6d2ec217b22b9d36f11aa232418294f92cd100b6440809b1c3239243ff802d07be0f546c48e6d045e5704a2496cb0fca42b2016c09b1c9210ac18298831bb232fc183828b2ca202c40168d888aaf1a144534231845e0b6411887b90a7b208423f450781a6035467c42bba5ea55f2158c2b10576106a254c4a9016a02cc63744a99b9e02c465a447991023a2a098c3592a0604c20fcc5070fb904c629e81f91d1a3a9c1ac81311a72113c23c8e1b0dae554c3dc80d30da62d1223cc53d026234e461981f91d1a3a9c1ac80d1089e12a42318e6f075e051c21ac43503c2208446c91911476243c49d87b908f112a636b80d110fa1ee48154435889e0ebc0a381e111b2235c8c8890f124a24ec2dc413186b228dc29e81f91d1a3a9c70d813119820e0eb9980b32fa904c61ac98ed0db206fc234939d25ce12a4b4c97010262001c00b80a52392173409f41f98a7a3a9c1ac81f91a720e0c70d8459058a15cc660438388ba0b142ab8cc083f314f4753835903f2330405996433146019422d81bf0a260d64a51853d186610d4239830107220e0c6c5935325be01f478a45738aae156651b8e1a8aaf02cc82080d1115222acb9e88c907e2586a2a9c0951ea5153621d84748a8302cc0b1453d9106030229bc07f2e99006e0c194488007006c001452980361fda087c01b021d145600d889089cf006c37e449b92ca31ba060c0c1146e0d62060c0c1182e0d645fa849b03ca2f0422a82c5175259ec46a88c92ca20c145f1449b97ea3094182896517c50306060849b09ce540c1ac44e789ce0d6451b85151c1e14a469585370f46587229bc0b1060a373a294d643019e0c146e7966300fa0c1c6bf451581660c14289c0c90a861f54280c5851f4d006600c8ac089f71b4c069963689cf0d6451b84e689d31aa440297e289cf139c0f28c4918fe150c3dc8305156e31ba273ccb509d2139c62444e9860a31bc4b2886318fd139e2a18a370f7246d463f449b81820d6424d8ca3091e28dc6ff44b985162b2a24dd5031cfd123e06a82d1816616140b1d1852c3903061ac82c506b228dc1ac848f02c6346c24d8dff26de23544f189810b2e1b5c58680130c523a1435487fd018236f42178865156e1e2c3dc89da81831ec4060969b253a043424282d089371b4c6ff845501a239dc03f85892c4d123e1ac8a371cfe058c68d8dff0da625942c282ef1b7a0c0c6b744898a2a1d8c9ae4401a86648648e4416386b228dc1ac81f91bfe03142cb8e7f12ca36f422081630ab10e3635893e286b30e347588359080106160c296ec88f35b0416d43a1889a0a2cb1f962a871b22041cd835986b20e847588c3102ca218c65f8e1901aa11e41c6447b861a52b223cd66300fa0c1c6c44477903243ba23ad6a722e90e8644083590dbe55740b2830506c90d661ac83a11d6210064418e8a87430d64440839b910e3a321b8c58f0dd10d661ac8eb105fe30c41b8838d860a37621b8ce190516117469b80d12e7a22a44638969156e59acb2883071d4a32fc6c496dd23b90d6617f830506b22f045fa8be308aa2dac53495fd184a5e4c5d4435981ca0c1422e8359086e11cc183838d06e20e6c4408e1a873728c4068845505162364457890f05b61ee491d868923b602a455e438d9a7233e46738cd312ca162c06a807d1a563ff478f859525d10d66182835906ca0c1c1b8838d18fe5ddc6a9438d8d9a28c446a88c92afa0c9462d43718d9a36641928d4086cb330470d8a691bb50d666248cf914d2339a1abc14722150c962c582ef81a2115403e962685d711a40df84390e2e5704178931128910ba6a96823f00d64e1a167d3af08350b16a4594670d7206f436b854329464cb49b3854709d2546c34d42b5a8864a8433441638d72518c8c0803f02c504c621e94630d721f1409881632d622c049bc416388c2058c04e920c846b1d9ca8f809d02ad0816ba3924083e31b6422d84392d9a27cca2141e58d6a165c98e4165a73a1b7c23481bf060a48ecc4192ff10c60bc498a8400804f088ca3a802682431d8c09040578db6015a050c6db0b4a1af44358871101a015e203840d044e568c43e401f8e82128200dc057046a028436f85c902ca0b143dc801b003e1a9419241658142007c0f8963d03c9015e02b80a108ba007c16287b9046a10e4175801b0d4a25c43e187bf151a104c11382e903e20dc202bc0a108ba0b1417580570f7e089a02bc01f0d9a0b143dc82350142006c352805729ea1f0c3df8b710826160c0f8850080af007c36682c50f7218cc2d482b5104220e40b287c700ae2baa0b2c2c5046a028422e887b0d1254c43bf98b50d2a007c31986cd08720bac00d86a5036a08141ab838d028a0bbc0738fb502ca0b3c1ce42ef858a028420a83a107360bbc167c3d506b1081611a80a12a62007c31982c508720bac23b83fb040a039c3f482cf028a0e841cd82ef07aa05241acc2c50f72015c4fe42cf803e1b3423d84770b4d08163bf80fd040a1d5478642b5803e1b34319801b0d4a06d423d8477056a12e4c1083fb07ea26344ca88c911ba073407681e6858b028423f82c5046a10e491d868901fe1d8ca98878b170a208436382eb08ba089ca7a801b003e1a940da8477059e18cc77584b8859f007c00d8adb28f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afc34d85212c2a1e14aba928f06f91e1601783e51fed1e0692186db2aba221c0fd85ed0dfa46444d386cd01ca1cbc2c58819304e1ba4314830307c640c23bfc851206507ee22086db08d207ec9218b6507ca00bc44388190d5642fa3bdc8811c051d9e4408e308ec312c428e475ba39a5f8a3acc4e509b23da2320c6a5117e1904c4847558a460364b0a474fa73a11a411382210e8b3cdc37c473981ca1cbc7ff473381ca3ff4397c0d301aa33c234bc6db2ab91a5654b8627865a0d2c0954295852a53222d9c8130c4d01b62d2861d00da4b3a1fac6dd273a11a434b97cb2e9e49cc79b96991f725bfc05286952891086635281b50d96586c059852304320fd42d9899e873b20b41ce472b8f725ee209ac6db02691c8635186a5194d1c6e352869f19411b9eac886e68e331c3c30892e68e2b327c714805b1ca11c3e1f2802f216d1c1e22091808e0b511cb0846e7805e0f9485a46e38f0a0294295402f8dce00bc37146fd94620d046f746e7805e1b9a378c0d319f91b9e1e483bd17f51b8e60383c31c3d1aae94c8e310ffa38aa34bc4690f421eac113469584061efc3c44687876e3592332c6652ae91a1634593ee8ccb530c1be45c18ffa170231ccfb92fad18c6ab88b7914564532316d3e127e2177a313c49d31251896003813f1409180e0af86028c47057c30f80630355188631f8d188c331a7c3508d288c170ed4a564375845e0dd2304d4c12a72296a301c1550041180625885168bf3055408e81ac8be73ee420d45ed9102638c68f45dd9102306a2edc441149116a6a3b92ce88b30c1415a42e3802a0ad42d480e7aad21b14a98873b2c82469440d87e52a9610e4a2f943923b606f415c845901ce0b8c23f42b985723e2a2d4c5a9002a1b140de82b50872476caa582ff29ea2e1459782772a6255a404f87a72aca176c22b97db245a11cc0ba93170fae4a341c0845f2d4a334c0688d528bb7005436282b52a9655a48ed8b2f013e06f421c94391f15175e0c196168b9f0044002813e8b9700e4c624103802e040ca16439b98565b3c61842b58736540c00a839b293e0ad425480c9146e172c28345cd8d6e1f543ec937110e1172e00a839b0d6e544406642b58736005415a85c5aaa216fea7784f2856b00541cd84450dae53c43ce9569037a0ad43e787d910ee52f40d7958f0b9617642a58a04856b0054ab48811002a0e6c36b82b48b6b0eec08887988a9b0ef4b1497b711920fdcaf1439b87363a2c00a854d0b6a34dc227967b232224ec04d8e490f6a5eac6ec45b58b6a218c70c45b581aa1ed46ec809b1c9203343dc83bd074115361cd8e8b002a3a942c285b5197e02ccb9988c7119a46444578f1d1c32218c2a645b58b0a049469b844f31c61b4c0698dd9016a29d21cdc01507361ed4acf85b5110e328c6de8d1b0b731a942c580d313b116d6431959f0f6a221c6518dbd14d237fa1cdc8870735141e07285071f01168e36585230b4516b6bea9732873716d468d86cd0b5a39fc65180b30b1e0e6c00a85b9019236f47d3957d16d6231c46688c91bfe46444d496170f8e1ba42cd97030c52034c1a095c50eea060c72945b98d9a163c53386890d7a55746ff8a312322269cc1e86e88b6b39fc2d68ca3002a218c0668dff0f721f0c3df86cb14d203546de9637152e10a40958e2c8b5b221c00a94f10f3a1e9c3c586c514ce39fc6de80b50b52346c36694b301a625a48c889d306825ee472987b9041d16a6092801486935b9450080e130e60d222d3c63f1ba915f646497328aef240420f844d05161566bcd97e68a9b5c9c69b449b8fd604242d6439b8d4a1a8465a436580fa0efc0c8426fa54e40ea098c803022a5fc202dc30d07565eda027c0e5200d00b60a8811d00b50056098802d0736376c1b28015299a330424d8558802b00b40278d3906ca0e6c6ed8131146e386c0688015198215dc7538b0d0cba19847568e9d0d565c9200ac02d009e34e41b28a371c360344098955126ce392c072865d002a3ab2027c365026200b41cd8ddb146e4e74a8180cf1d4e1614137804f1981126e2a187b901620a2c24d854d144234e22a6d53f1c96528c41085430f72628ca4c8145121a39ba1b2c02d058b0e6c75882c519821a946ed83650b16218c4ec80d31a710b1616282ff058a00b470d81312c823ab422e8165093654bc0728e4b002b206400a449b819e03449ce8d3887370c141cd404f809e4d9a1cdc02d07363a3424d8cc10a9a15dca818ea68aef00b469c8e8d084628dc70d844d2d2d1536016839b1d1a04c40df949928924b9c9ce8469019a39bc410875d028a01bc57480a30a9a392a24dca370dae04c435c95510882462c9b391811c965d440d283bd01ca141c7fb41cd88520732247c58f15850e6e18282c5805a0e6c758402d805a28dc1624395807a06ca162c02d2a06123c1ca82c5038a0c140728507019212a47c0448f805a0e5416281c50262116c18296392a5e0324254857710323ec2162c02d146e00b4a81802d072a0b1463f8cb5060a126a1cac02d146e220c1ca404f8dae11a49739701009d11e60729024872b00b4a818395194637fc2478e7e872b04c40168dff0d7255449b3932d1c5a19743ff80d51032401c3ea8394805b11e4235802c8aef1ffc3fe8e4488f3220c23c40bd888202f22b9c0bf23b900b601682ff08f1) (q (ReplayFast.packedGroup 6 0x8a436286db08ba21ec414882524761efc3f0814302361e6406481050faa00622a7c1fb0db648ec3dc924304721e643d0858f0a9e13bc0b288810c92320c6ce86cb2b5625ec34a454f8b1e1a843e044ef910233f211cc1fb09de19cc34e866f0d421a8c37286db247608a42a787b904724edc69744ef83f61e6436d845d248621ec91d88290f7213bc48682290b921b14448828b04521b1436d85c90f721f8418d811b0fe629a45d28cb3192a322432486cb0b16035422883b7084e0c3408a89130d061a02448d2431b5e31ac6e6805b112124362d1828b144229a4478816511e7220469748f1910232e22d1c8811ba513be0fd85a309de08a436286db0b9229a44788ba70c7e219a478c64910cd13be36d923b0db617243cc888d0b1e1ee427745a383f61b6c91d87b90f3223c45b5828b0b1e1b6c91d87b9248629a447981650b46233a479c58f1166168e22885a291e322dc2c7864909df1b2c06a84ee90cf163c365886691db56ac05b974491d31b2c37448e591022f12471c583312123864408cea919f220468948bb910231ca45cc6cd1f8922de4408be69167220464d48a5910236a2451c1b5119e55ca450c1b52ae610b4467489f87660d32449c6c5045108e636e82388a9f1a74114926e847308e42a7982691230c6c6d1488d8c9218fc5f0488b816a6142395c0d50e5522261e191c6910b02cc05a8c6090db1924323863f1839176e4d389d32e0a176a098c3c902611fde42d8f3880df11a403745db8b061fda0b4c42902d10f761ee85da8183217c06042df88ae0b7a434c79908b11cb602e93a6870f1cb41c3471588d22c82387c63531191a5635286e8835f11140d7456dadd2322218dc32d087e189c095868b10da1e9c0a1820306350d5e2128423197107ee44381fb06ae160c3c242d785ae15b416a4627887e04ac437435783f60d5c92186cb250e160c68b8e51111219242c38147076e235c73984bb031e189c34a8e7c8c4f044c08a8c9f0c4e38a234ad24f0ca21c3a313c6272ad10d5e0fd8469024a0cb411392430f4e028440b83570b0639f21abc5830e2907ee443869503f637ec5f68cf10d42490c6f7845306ad1a5644386949013220472b46958d2a07ec3c088090f091a56921869508aa07ec44588691ca219240a38885221521a634a81fb1013202444543578c920d5a404c6490d42490c22a86cd22161ba40a389a7232221a234ac1fb1a2e222c9218d0b08a21a8432483b7065a1a54ab494f131c61cec66f86e704060a2c365880929221ba467f83e50f9a269c18684271e063c1449646958c921a8462086cb0dd252544d48cff11921a54ad58cde911717746098bb90db61b34350832d26de036429191912c2a269c41488250dd2050c1a298249113304c9208e50910b1a94c2f835b193d21ce62093e319fd21a69b78d0a90230b4c8524719b0f632420fdc8870e321e1438c881103f61decc1888810d96370432488678dd226b4425c8af106702d4820481f9102370240ec8811d111c66234832d2486512411388290f4e0d14c128719102f10fc407886c902317740928bed17421e645348bda8457220465340459b2202d46fd4041845601140208a04827f04fc04f8a04852b42d4bb790bc83db0a54c74416b82d620b40f6480da28a45da2f9d8010be51f863df87e08ff7406412890148ff3571446647f78d96529a3fac77701f91fa64408cd68fc722045ea47e188ba089a3e0c6490d9a1ba44d3919113a629ec3e047df88ae48b23e0c6cd146249046f947a191022fe23ccc30503f51e5e438886d0d7a563a3c8c8031a690d3e0b0834e8f1b1a845438cce8f131a945438c368bc300f401c85e08e9f017c03194ae8ba312c403842538ba21d3c12997488e9f425c12590a88dfb00f4c3c4259a1261bf412c824b22451bf689e824f222d187690d861c83d75d3c22d86dd037e07cc0f580a50c0d17b60e088e88b575bac148448f8d461a8461443f58d9a1c3206fc0df01d204fa14ac5ab083507ee0fd87b50db6557492188870b161b2c8c685ed03f60fd421d86db2aba0a521fac1fb0f6a1b6caae88872486162c36583f5091e17b63c087330dfa16548c889a71102329c73d86a50c8e1ba2247c3f503f61ed4443876724861b6caae848f1102395c653805b1d11123e0df86db0b4a1aec34d85272bd10a5614a87b10e9d0fd68c681fb83f61a5444386db2aba1dec2f6878507ea1e04440848f194d0fd636d955d0bda0fd40fd478591023a0a3c0c8811a3d17b644386db2aba1dec921858b0d9603543c085ed0dfa236446b9191121e225c49289a711023a0c72b86a12f721ba441d8855059a0c0c1638d728f03221c36d955d0ef607ec06a86cb0b1603345b287b90f02220474186a109df13bcbdc4781acaa6092373c32d040603f43e1949083f71a5c443858b03f62a5c53386bd284a563c34587af29e2110c37092430dce1cbc07287851ffa166c32c87390c421bf446a88c90c7e39f4715807b19411b9e92194492d964e7410181050e861cd437c8303320e503403483e31ea618c46b598390dcd07ee37086db2aba490c44387670ef6162c0fd80d50f121e043dc80cd01ca1e14399859b0cb20c0c39c83e310aa3fda3c4c42b0852329a3c0c6cb11023a0cb1b8ca683f71b6caae9243110e162c0de81fb0e5e03942f687810b4a) (ReplayFast.packedGroup 6 0x11a436f8863315e4b9a38bc5c903f60ad431a82d30dc205c44f79077146a23ba1b5c1fb02360b4c49882b50c6a1b842e4832d06d60334a248863273a27143e188272f965d3c0a18139068a199c3c3436b823607ec16989310dc2172419682b50c6a1a94387814906d61c5c21f924f146a189c18b878520ed0dae31a86c911920daa498c887193d23be35286fb0c6a22e40a589f3119f221c71448b9910e39423c3c9c320851e1695988ef0722060c92697088e2f221c45c470f910e345a37dc8871cfd17261698415910e1e12192c1490ae1046e0fd82d3064a218c46794490242105438b87c30dbe172419684390dc2199c32485070f0e060c37d811b191232cc3f9858b0e1d141e28394488df71c5c3e186df0b925124196885f0f0e209c0c1813d1386050c498811b20ce41ac83187350e8641a4182904f09860324a0a8f95129a0a944e386fa919f32d44348e0f14d2373a192c41505a607ec37084592c8e0bfc31a830707460c944678a35079a05c44f79076864b1b2c6228c57064a31f2467c6350d4a233c0a485711bca25562c583f4919f1b2c68188738b1629c211cd4a1047110564fd843310e60334a24875d10421ee40df86e103f60d6431a86c924de117416988f108ea218c3df84150b161ba44d389a91356232425d88cf13ea052cb9780cf2c225a2c14d8301110225546c148cf88660f340c183052e12636446749fb8dc207ec1ac86350d920b4c4fd49fd8dd25cbc4d349fb91e2162c53888811c8521ce37081fb06b211741698873086611cc47883cd060a05c44f780c90b4602c47cc49f59102399a4f9c3a90ae121ce0fd82d310e627ca2b8c57127c521ce31a926f11e223cc0a488811c8621cc9f149f391023a9a44ec671113927c6338896d306526964d289aa93df052c0a48d0e93cf027c0634627865a189c4dbc6ff136d04fe3628445133e04fa4e2c32d019a51243e18817904e060c0a188168f0f10fcb2d8717079a51243c3882b030604ac40b873f2bd904564e18c89022a32ca4e1c111022638f24dbc7c3041d25b6229882303912586bab894492bf52d44db494f816236ba467d5731ba522e64a78c9e90e704441e191a88fbf0eec20f846c85a7221c169473992124a5a372d1930c4b10843cd45db8f7222e22c1c6e3273915c608891a885a70b4c06687b90d42192436585830bb61ba2283c82f019a1efc431944908d206fc3f287ed152e106c14d967d12d90dc631a8a7085a71a840fd86e105a60ad4364863506e2162c28386e90ae2557434489a91192269c8c89617065a20ac4cf8627088a5ecc439457182e2276c83b8a35005d141e1b881fb05a60ad431a86c90dc21a842c586e9134e26b48c888af12c233c4419873919be28d4c7189c486e307ec16982b50c6a1b24350858b0dd2269c8c897b30f010b4e28382ff05a61b1419698e30dc207ec22c863501ca0dc43728a350f06189c0b886250f86052c23f908b1fde1d8c2b890888dcb0dc416998e303f6116431a86c90d4204fc312858f0dd226ac25d8955060e18d43508cc710ce3312312c6a119de219c66e413fa9e21e9c19698e3086e06f422e820f0f862c4420981430fbe0a6c003813e8a0f0bfc0fd84590c6a1b241b886a10b1e13bc37489ad115e257c18387e886e307ec283845885a71b840fd84590c6a0c1406482d32c8e0bfc1b88a35079a3ea40b890770292222a1b8c3710a0f163c31a86c90d421ba44d089a686e318d436486a106e21a844d489ad119222bc372888b208230ea169c305019207ec22c845d0a0e10cca8a82ff08e6163c07283cd02e25d843128f9920ea3fac83788850faa0b4c83c462582960524467450783f61164350858f05fe270a22cc2e308b2032425482ff0a0d06e610787c3162206e40a1922d2766189414d49e5829608bc84049df910237da017c02f07ca41c24edc14b0292342a386c5830e1927664408e8c939710e4aae8689133d27164d389a923222324439962508aa31e49f18de0938718d436486e9134e26a48c888c913864dbc4408c8314e237b24e1c8811a124f8c62649c1845e42324dcc22f1f7526de22286c5037a116cc4196a3062609dca2591cf07ce4e1c04f930a936b20c4b4749a5897625524d1ccff18822bbc68c49a1a3225eca4cfc32d0bae1e9c43849998876596a4c7c2f1053625b6b45961092d31b7c23496f492cf167c6fe496385260124b4549618e5e52c24afc07d2cd9257603e975c87db0fb4b0d480faca636aa3c1d569101e53c40de84331eca1e0c3e7820e89031b7c2348f3725ce4e740df84390e2e591c178848086eb11441ba495b952e0cb4a2480cd0eba04aa4acca97170a0cb409586890f8648ea4abc75d08e90ece1fe8334822f045cbf3437587660dd24aac14b12891c3e08a870e929f4f8c714494b8842108c635494580fa0ecc0c849378c7e1a5249ac6bd2b4e0282499c3b7084e0c3408a97a681070f0c213808292631cf43a0988e83f71a5c0fd492d8c9229c2486c13d1f19224605a8c648f8329541df92a88dcb4f8cad58cda820f117436d81f3287606fc21c923b10f60bc4414841b0636041a341c7ff28e11a064408bac8473114411c454f9102313211cc22f303107ee0fd82390db61174921887b247620a42a78df31102384c3df831b0b9206bc6f28e0d00b631f22a7c54f03f6))) (q (ReplayFast.packedGroup 6 0x28ae3ac8a2a821710240854177801200140bb4a3585e25b12519c7cf019928be517824f04b63d82517d125049a3dfa3acca2f0eb21c5a517c4d309be13847b64a2d9eee61142668f6e94573dac7ba49f193e233a2514cce913e2341a513c001208620fc82249fb82f227ea512c0050271287e18689dc94270c345094a1b8d7a299a157c603055d141e313843f019a0c6c3e1850694331eb41968971068a101c3e188790eae1f7218ec4092fa5047e18e811f2975284e44789230c15283e7af820e941753542ae810510f522761969449019a1d741a24101865a26dc080418f8222063c44e8570941335841868d68940f18dca4642eb85d64e72190c32107c9227644e88bc9407200c08c978523aa54824fdc63b07350a7e225842108da24f40da829e93eb10fc13c429f82220c3414f49f1841633524e3d2952a161582241c483299e271a33ac55d0abe127c29380208aef2324c3f81c70cea15da14fc9171192072c0e38335067219d4152829f163d2786a84929693870ef44e1420d879208324eec3bb236e1f7a1f7c3ef2ffd010622286c529ee01024ead6bb2452606a49ac32d2c2e557434480fe8a27148c2894817841635a2403c4612e2d060e19681828dcf0c6c1a54183926a1b9c1138203100e3cb2080c32d068a04043d3818302851b96372936e869706fc9ce846928920334b3e895686370d2c18d4627865a189c959882b102d14a608784e70a520c4419b478d88461e321a6c823076a0534b5d91df0699271e21497a88cf3464433c49c5878e11b249ac6530b4a24d20c1c183277113b62cf862f09d9270e1e38d609357150ca5187d5135507aeb2186d505fe1adc0f549ab8c221bda4cac0d501a62eca4b6cb99029a2e7a2e0c59f0b81253640c8fdc91e7148c28989e081af28dc06b48ef8d4e46c2289c6cf2abd080621f8200856f0adc18285128f071b4c479453da5ea48fa289c2b70f0628dc2898bdf17e2544c5d2842d01620a2c511854318521ee4358965101aa231c46691831212241416c82a7049a0c1c5e841eb83d6510a289d5130a7a144a2d6c40526dd0ade3c18a370f0616b4a4f82b711de30a22b3c567127624c622683ac856f1e0c2d68931293e306c15b8bb90b0a2fb406a80d70a822e8215bcbed01a211540ef949f18361ab436b80e50a461614369967b276e1d5446a87b9119221f41318463174225342cc8c1129360ada4a6c303180e2fb45e69539129924c63c189310b59253611790149263527c4a689308afb15f449e494da93e0c0c4a689311106113c5ea80d10dae0f1c9b788d92322243c49d846d07e20b1c16d8c0f12bf1ee450a494d91062f1406b8383175924c64418bf891e71ee49db43ad875a11b2462c183256116b63c18a370b591ce6c03989e8b9b050c43845ad8f0616b460988830b9a30a22d6c5ad118a16b439c896517b51ce644185ad8b5a173460d45ad8b5a17345fc45ad91e603343dc80d70e7214f42d68b9a8e73113441980d50e7222a2495c52301aa1614367891281af0334a248469037e1b5c35c80c531da1664b8092e7273a075c30886e301ad23ce47985cd17cd23ce22688f30b9a2eb4495963b056a0ec49218c0e8b9b1734aa6492b978a2eb4be8973291e7113447995590afe02d4068978e8a8b0d6c2a248f3884211345e281b929e202d45db878b07625784ab548ef9106304a462c88317d91e36bc283b9268d1e0e3c683050f1a0bfc4628be5184e1e0c61a88ef17ed1e0e5f28bf705161e0c5e1878d11e630341868451184e02d4213895f175603243578ec5114523ce3c68439084e309cbed8bd3041602dc4af8baa8f072fdc5f28c270f0630d44628be511df1ffcb7047838f1a309c3c188c58136300a3c1cbf7084e1e0c6068fcd18622fdc22a88932d2e2eaa05bc0b72d5256aa3d1c44d074a0c3455186248f1b1e34431878d18322f0c17c844f0136300c1de8abf17c91e3660c977d184e026c6018c19083e2fdc22683bd08da24f4464807b175624ec8c8878d024a2f0a3c6cc190f0f1134b3d478383722eac3d195aa8ecb05144a091bf2c211c5e8ad916f09b63dda2e4d86330c23d9a29ec0b501662e6a1b5cbd9045e2f1a189c11b05a607ec370813f062604940dc81710df618d44f7836b146a41da22cc21f1cf90dae169811b062606e409281fb027e1bec4f78171005d06e6a7887a731c61b141968445037a118c313899f03710c4e2e4813f82360b4c0fd845d02ca11641b583052ad21fcc09f8171062627bc19686350d961c5c338869f0a7a343c6818ce30c32208c1db830d084e104c2fd87c3131a26544c5847f122e231449589d50eca1d8c19b83650322619cb91837b10b241f4392845113b914f64b6832d1cc2034c20992390f8614f238bc9ef0c6a1b2c38b8d0f1a06338c2c58823076e0c3421386e9134e26a44d58921122e12ec44a972306f60cdc0c8986710b2114439298b88e2f18d4bd9858b241104fe3c1813e86d70b4c08d816503f611641b589ef0c6a1b2c2c589f50e2e46444d389f10dd11c5e56c88f286d707ec08d816508b218d416986cb086e5f6c1b583cd062e0c14a37858b304e1ba44d391912f6623ca1b5c11b086e5f6c0fd816508b218d416986cb0b1623cc0a497b311ae464425d89a70dd21a8c3c683651c85046e08d82d303f624c41b587170f0b) (q (ReplayFast.packedGroup 6 0x3437d80a300160054a7a88d3062604dc48941678236309209bcb6b17c5003600686fb0a5a54fc0fd400d826e059c37d80a300160032061c0730ff500363cc83db02f21154366845d0db6123491d831b301653e443d800d01ca1f3c3dc87bf0f861f5491f80d111b2243c94b85a30d32030c65e858708aa1b3491f80d111b246444878897134e0b642c595fd11d22d4c2bd80a9015e01cc3fd945a8b0f22cc068858b156e40541178c4e826f04dc0b3433f8d9a4dbc2c39208826f1bec051800b03f61e6437080e5067e117492186db301648ec43d8609026e1f8219fc7990db648ec3dc84550d9a48fc06888d92322243c44b89a7252e22344b1867311d1059e37d80a30016059c1ed8799067e338ca7c8a6918890cfe3cc83db279253d4921952308ba1b6c3dc87bf0f861f5443d87cf0d32030c4409829126e33aa0b3c6fb0146002c072879903f653d4370845d24861b6c43d93030f721f84c058609026e171cc1588e502ce220449b416794e6331209bc4330b4a1aec409849d0b66059c8fa860d147a025409b80712bb20cfc239493785e2344a489c2d31781234e1898c248df7221c37d86a11226028c0058d1b0d9a2204746924f307a1c3237dc91311a61bea489c8871226234c05189370f320c6c5b5881e926f0c6c20a491380160c6c31e48d391a6028c49b8869110e5cb4489495b8516541a49bd655110e1b0cb96985912aa4694c1248d380161e06b96863d910e1e022e3c6a30d3e34d214dc63f1941028e2e380a31b1e221c1828de08147171c14d85c7110e37840518c750d4a55f446489a90c8237a4114800b0b8e33b436686c10d7a37946f3858f126d028e2e388871bc210e40058ced014659046f3863d043e517c6ef463d8b8e221c6f086c5045237a22c8c63d0b221ba22e3c0a32a7e171a2dcc5b91b31171e00588d30b8e08f492788871bfe37f410f86271bdd234e18d823c8b8f221c67843598c6a0d62051c5c701462fa44408ded0ef753d409f45c78146221c6f043598b8e5eca051c00b06b2028a385c4952dca5ef49bf44759102320a1acc359176622045fc924f0c4e0c6c5f98beb043e2fd21acc13f29ea13bc366813f29ea2204324858b06b21ba423a8695190511d6a7a965508e90d6609f94f50dc2269c8c88ad906b237da2e3c8d311d10d6692197b306b111d6351869f1c2d028e051972d047b221c3bd40a3910e08f2005c0a3110e002c23a8de1060a221c051800b08ea3784b1e8de91b1e171c63a86a52afa1b9e46489a90c8318cc47445c7910e028c005847502ca378223ad6d12ce231e423a8dfb0b1e171c43486c90c661a544d488c904c6256c70145c78dce1dea23ad6d113ea1dea13cc97b2af908f65f682d31bf5002e36f80a304f2059411e8be90236002c14dc8811bd908f628387a10866141c36f923b0f8651240b28469037e046c11e8475060a0a6a292c9a511d108f60b287990a4a22046418d9d1c2e1b2c11e429b8dbe48ec3df81650536263a13cc0a3110e3784283877a847b10b42c5864083131c2cbb840a3814608f40c488870b8e21a436480cd0f720c1464286a50ece18cc221827912ea148c71445c78dbe11a40df80bd088200b48cd8f370be6512211ec1890146221c4c389b12c7a1b7c066939d05d628d43dc80cf002a10743648a7714b229a4b1b85a2831306240518887047a21a436480cd0f7229ec5fe8b9d0d4a18cc4408c050b8e3004291897494f708f408d87b5060a1d9a53cc8811809062605189870312261c36f80a3110e046c53bc9b10016296453488a494b3220464749b19b3e29a464249878146221c11ed2ff024a1d9a0c4cbd714d22e720acd74f313d032e4408d7281470624234952f110e06245b282b5019610ec36f84692e0e028c319830312b608ac35288091102035447488231ae629ac4d340cb831211a4a978986814706fc18b83d102b2032c7b2961f2c22028c917823d01c5261e44381890dbe11a4b8386e71227220448942df917e20720c4c2df031125d64b1897511d1258e2c580d50af10b7e36f939d08d25a6405292e7037e25a416f968b03f648dc21996a72e9e0334a2484730eba12d430889b10f7e641c98781d110da162c86f4525a89203343df82030f521d7436f8469037e0cfcc8380c285e31144488429b819a1efc21981bf062e0f34bed82df05e24ecc14d99072c2229644b1433f8d7648dc2d28813093a5adc98a85e6818748dc41282030a4e1494409833f0185258e0038f5c8313221c36f8469037e4b9c4b4969912c611a436f8f370a0e06fc40f80cd289229a43e1822b087a06240fd847492c71e644b14913994e29a46e0491185161b2c06a858b252e244c4888673130e23a2539c07d14bd26c64d8939c94df18ccc264a6b924224241da8b1b059a0b1a532d63518d1297e2c580d52b2a23a252dc44714692966526944894af56ac5f146e7887e0cb437348e391c656aa52ac62b0dd1294e3dc83a091d3162c4744a51889e2bea51ac1bf08d20334a24939d146a4b9a527c30d08a25f9c9cc44ff8d6213fa526c82b104e05042924a49861a11445bb412d8d7604b2523c4270d5e02dc1fe9764938f4aac4e34a4587824032521d0932a1646e2520c255201528fe0a6925f303528e6215885b13c6535a292c55d245612742924a2f945e3d6c8898255220d) (ReplayFast.packedGroup 6 0x1aac80f42978c7a034c2c586cd06460e3c17c881f04160a5c17a98070446424c2ca841530622d2a14bc40b052e10443ba86fb0b16207c13c944b04550cfe20f83b908d90abe31e86cd064608f491f9191134e221c5428a570b22207419f8799103e29a45b5822b055e105219fca570d9a48fc46c889701a60cfc00a4a858c7a08f407288870d9a48fc46a845501a6162c0db8a850f32490c40f880916d60c3420a97e70b2a3b3a19fc33f0ce62b4a542c23d0b1618f400a8a85082a165439942f19cae0bc46e04aa5a90e24ea551c3a708f5144e2c58a8287f71b2437489a7232206dc39783f503ce37f46fd83fb0a251e6e20f83b90f352a8620f96c6953b4aaca3681d695371e2c3cb4a998dc61a6a54ac6032a6e008205bcd0b1882016c68c402b8056082c1fc80b6952307ec5484a7f884e29fa549c30d0516082c11783a71dfe22d2548cc1705a639fa547cc672f0a36ea52ac71b0d923104650871914a9238e35288e290c3082c145885b08a20c341d3950f10c222d2546c3c3031d127e145849f2e825e34154467d8cfa5c8a2bdcfcd0af52a2e4408d62951322046844a0f94b222cc29c854f08ea1a7e06c869e93fb4854a30806903dd1d9e443876693e7052c4f949939bfa13b4051420f88c60cb443e8a0f041e1a243d3886a92531b244fe467d924e24a444b89930cf904860909448867f295c537833e950b1b24319870c95071b2437489a72322594c728870d1bdd2a066338c850416314a38cc9a71352464446496530e31054e5fe815317d929fe40287930eb529ee42d880527e929de3b386ab30b25fa440e4a57910e532a386c6a10e19293e22e8439170a1ebc54b86890f2e2b820a9cbdb02a6301a0adc15b035528fe22187af147b1e5c49a456d8d4249bc2b698568d3f08bc18683a70d3d0c5610583148d3f114c51f45918d3e16424b1c6cb12c519d635d8674940f1b3c50349f5889e11b205bc42d016d170635485c0938b11344e2422b910e08aa240c2eb090127b636993b68a8b567c2a2477b82f21dea4adc45112b51d663148758827f05e409f49e58b160ada436c86d291100362f5800c936f1c244db431382f20c4a247c48f056d27660518dea85af0c8c16b4137864604da169c52d05a5046e0bc811a8207070408144f394c213ca4e4c6a50d4231aa4dac3ab061a5f841a049b184160f0488449a58d8652aa4c7c2ff0145261e1e094e69123224464a497b989218ac62349758782082ca80496d90065faa4a7c6c90d9a346a0c2c427041606121d9c3b3054d149e2268cfc893f34241058cd6855f1b6cacf81bd0ca60df4aba9237093e4a3c29382ae862b0f0418a4185874e5f120a9c1b7029a061208fc153023d24de35286a118890dae1b58dbb2f0a367a1b5d5ab06d639f408c8e288e331c64728410baac6042cb80491394664d3407b467f8f5a2272096c6bb0d36149c09643498cbe0d2229cc88118bd0616228830d0d920eac3198823149e0de433f943c82af4b9c0a884690dbe2d940df86c302165b5434d95192891042eb6c810b02a206140ab410b88ca14e40f9811d005a1a44085471392d61c4a2a6c4230a9923b623492e70dbe06fc360886315625b544f64483861a0eac24142bb85765992469cdbb0c5636f22d3c6330b4d227e21f889e901f203c6de489f87b64e92446ce7f0c5639f2445c7d929e1204e31f8c6c8ff71a8c3528c728fc3222c8818ce28f2b010ca614781833a4b9a3b1c63f1cf91c8631f8dba891b02cc4a7448989120c8c17c82d689130c8c16b872106261d8c19182d72aba1a243908313091210fc438878b0f021e5417f888709191e560fd8c2517c651e41718ba88f030c4c44382ff17711c86390832305ae5cb43b1c2ff0bbb221c2ee4721910e1c84b2a87632e5a0c8c16b877d30b21e02390c7632e5a0c8c16b877d0e421e0634b835913b11df619182ff05ad1d8eb96848906460b5c17f863c8df70504bc346998ce248e20b3c1fb02ce295c5d4427984f21a522e4d8630b9261845c398e48b67132c8b44587adc60d82244c32310c60b5a1b5c42d0d4a072a16fc7290efa27243ca42d7826e028c00582df05ae117421985eb30160394244830508e60f340b8976101aa3fac7fa896d14d20daa244c489249e59cc47280a90acb162c50644898bd630ac244862711ca2204617858b0d3e0fd2244c5eb18561b843338171091223942b2814d0af722046074489b01617aca7a832d2ad253c4ac6812b0f8611fc3ab87630fb2122404a9863183a2eec10f8c08867b10b447642d785be10cc19e81370146002c16f82d70bd605c40a480e501a23faa2b2c0e501a23fba16bc389062617ac37081710ef61174c0597610af619ac18285951102344c2b28cd719d611440a58927045e0a2c48782d720fd15ee31a88811a26279466b45659a26335c0a58823113d0b7e44382df026e002c5dc848d9102306c9278627182a087c60342df826e028c005888706265cb424682df2caa1c841ac42df891a1154b1288d511920c4cb96857b05be18d40a498592216589446b91e111aa26040db86c90b3e236c5c98587194e1594b434587b0b226d216fce89194210c416f457b86264634246831311021b0cb9684551d12236c410843d037a087c41e880930263d9491a810d27660772246c781062504de43486fb2a7e)))) (q (q (ReplayFast.packedGroup 6 0x29d45a982d5015209540ee8a4328da2aaa0a9c31302a504fe47288e10fd204fc31a807d09de162c3f484270646035452f80f90d46171c45588ad120223e418a849f1a4d011601983070066117402286db10f6208414d81fb0d86548c3dc81bb01ca10dc0de832307ce5d843ea87d3302e096436681ed13be08141d5899520261f8a0f6c6cd247e115406888d9121e0b6c14481ed0b1614844f642598fd2162c12c4045853606ec019830702e20054019845d2ec2011415796531462277a157c8d70af612ec050c63502920d945318358808b0114050429b837600cc072843708ba0c8ca7c964107be0f54c0897610536548c3ea87d3055e034c2c58ffc855f1c9c3f4429b8646206407280150d960a6c15782df9f9a277a157c1b7247e115406888d51d96401c7f9833306563f9cbf381a50b4e3ffa14dc6e111c21fa4698820b0b16425484986630a1e143422f41bb860a00ca0a9c58b091e030631983f4816f2a1c1ac40a19766331c67e8cef0c6a1a8c292404581ca011431a80a11a2633243518a72814318d418684510296028466b8a63198a216c21580d511d20a2c76395dc814325841ba404581ca26545e28baf176e2ec4215822f1d9a2182019c3230182221c0198863024a0334a24875d016e0ad49218825028602840228dfd18f2016c6f74045864603044438033016e0ad406694490eba20940a180a1024a4e7443488632e9e4a4c067832d08d20bc4191858b008a054c39089d10535054e38d88e8816f0334a2485eb016e040433f96a1037502de4318125016e264c63c40b7824a17ac0a988ed0bd6162c05b41538bd6218ca2484690dbe0cb42218a970f5e0abc00d939d0e861d1205bc71b0d960114374862b11a629a46504045935226b446488af06d6319c4198c9e806700cc921888701820404c1e86cb056a26dc1968323008a1f1caae8a3f0bae24d410786890f4e1074222857f10d61c6c05b86e90fe60bf44d389a92322232448b8a8f2afa314c54089872cf501160199243110e0304080983d056a011438d80b712aa37f42768c78816f0c8c4d188031a3101160199243110e0304080983d056a567cc71858b30be0fec05b8cf0806700cc44380c102a60ad443486971b2233c46f7834111aa23244b5957d18f253c4acf878b008a52cc6fd4153910e1b2c01980c1064617ac0a984672c2e1f1caae8a3f2d421a4c16f89710f5a2ac420587e5105e2c0c40d875705ea280417e980707c60894b8f92af19963f346b242df81820c8c443803302a628fc0d783450d420b7c38c864085bf221c06083230066054c51f81af068a17aca7886330f160b7a1a2cfcd11710b7e2c586a10a461ba44d389a9232225aca82880e835f162c68b8cdf0c661a8447180b50dd231044d4871329e1054e6788fcd1bdd032ea77958e816f1b2468b8cdf0c66163c3508427051602d413c86e9188226a45c094f080670b24443872f0d96030401982b510d2032cacf89710f5a101c0509303016e1ee491f845511aa2364464890f252e2a3a065c03310d20ad444380c11522162c0c1985f01960fd43908b6b0ec5032e19181af016d00ce16488870e5e0394060832d10be1b842f580cb0b1614b43d68ab120061ccc2ca8a6f1ffe198c2ea85d90b5e0d147fc8fe70f8600cc16f900481970c8c44385eb05921cbc07280c10b160c4c208823d0a26054c2ab8fcd0195155e0948a0501522832289cd1719be18cc3508866882317ac44380c1065a0c8cc7184430f5e299c3cb83450d3a60f428980b6847b617c11e8a8311a62dac446423db0be346468b823d19bd0bc655881052daa475a0ddc75d0dbe06fc19686bd0b0606ea157ca970f5e1f943cb882e835f1b6c196956929e2563c0d787cf29210a5e4db832d0d8a1114a7880ff0f9e48d211ec62b10cd032e0648f81091a2242060c3230196177420888632892033411e875d0f72162c06a8887052e216c351842b055e03044349243103e2024145830d08a20b72157c0d50b16208418985eb0c6a24a415788e90296269c4d4880913a62604413896314ee05042908a00852f032c2ee841110c608f406687b9110e192414b801510d2490c17842978822162c36580cb0bba218c11e80cd0f72221c3248a71045603543df94490eba208418985eb052e0abc413801b0b2a125c0a0891330aa22a429094be8823032c2ee863d082218f4366823d247e236445780d1062603942c585371ffa165452b4411ac2e1a5c410801506b2034c173c6350d310b762ab867a852f1b247018c1b1cae0354228858b0c6a052c33e40cb852e218ca2480cd047a20843dc80d5110e2d9415796fb01950abe00a8a5714de12b4b1a8979112e47844d698210ce223a2065c297110e032c045877910c608f4404845101aa1b2c06687b928921d741918015024220bc3f582af08560b7431482e70a3a08ac2ca963708290b764888303103d0abe319830305e1032e40488632d9608f42c5832307c6032c11783a7320e445a14bc2af05fa18f4157888701a6162c14b8a5705f2207c4408d7301020c5416e80f8852f220414b42e78c5260f495c928f2aa90a5e31e82af110e1a5c00a955d0d12585c41087c708ce034c2c583231ae6531c31983c1101226dc413829705f2207c1058411300e088c4d890930a1a143c1738f528823406c806865f28ea) (q (ReplayFast.packedGroup 6 0x28f2128c0c329ea00cc2c5843904a209640518697126a38fc1788c8a84b303445b589d11911094636680c329ea00cc2c5843904a2028c49a87970f1606ec644863307f5094615d8b6b1911030e06183050912119c061800b091200cc2088a58846328c406888d911ae46444878925134e23a43158db11a7e053411840c3801600cc209980b07b65c741828137014609640728a3101a2115446c9191115e269c2c595fd01f2030c3fd8640818702a451888d9121e115406880b1051614e416a822d04a2095406187db2039104e0198a59082611d6182846780662292209c03300161046544957d118e4644518898e801700cc431800a87f702d41b84375b06e36e21b8c6a1296627dc474436b874a2a821b2c8c7119246444d48a311a621ba21acc58f01810d1614596a88657051c42e4313957a26cc47442fba55651b40ee42e5b0e60a4216fc30d03f502f61459486805b06fc2208f37017a00b42f9429b919612ec172423981aa33da022c453029a0112114c0d301ee51740f141cda30a07320fdc28b114507b602f816e839310a4b4b412d8c661a52022c1c90ce2442a019c04500660c8c0968439060a28d2096c033060a00cc183804510c600cc0b2812d08ea0a6c2c580b10dbe1174b8099071f4d04b60f68045019a1ee4a248821006605940fd812d14d222dc2c586cb125904b621486a5008a03343dc944910421b7c43181bf00661174b1e95c10fd65a64973939d1e6e005c0a280cf025907ee45d853902ce22ca096c0150d9229a42c589292c6e18a42d3812d0b4507b6022886300660594b7d9243002a1b240fd847503da1e820fdc0332486005402296fb019a1ee40b281fb0d0214e431a858b01aa01f452f80f90ce622a44e9896283f7490c00a86c9008a5bec53488b7304621ca0b3c239154502de3658c3912f602dc61d413fb0ae0fd4315988116d631b2022c033008a1deca7a832302ce08a40fd82e700660114a7a877b02ce08a40fd8323027e0c4c49b82df189230e46228697030630ecc3e886685bf0c8c0198045027e0c4c0b394f50fc224dc3bd822903f6073416f88cd119623244828919135223a401988470c7e0bea0fdc1fb17810bee17d8697030633da17dcce719f225d417d8cd285bf00cc09f8323008a0c4c0b394f50fc224dc15781cc8453059c1918033008a04fc189877b29ea1b2416f94f105ce1e2c4f28bb104522ef216fd4f505be0cac17f8c3a86571f8449b86e703990b7e49b863305bd059e1918033008a04fc189877b29ea1b340b394f111260b8c173878b13ca3f3417acbd9181608a631986a1016a27fca714167808a04fc0b380330ef653d411482f503f60bfc5fa42f58452059c366832300660c4ca7a82f50b160cac34b952318ee31f43dc80d316720d02195c4a9192e114cafe42f58452059c1918033062600cca7a82f5119226a44639191119a10a4352832d06561a5ca9187b9068213ec6f9432b8d9a53d4254858b0dd218a4323863f068253d47348e631cb6104c06987712b8908a60b3803304523f3417f8c7684530c8c019831329ea08a2178ca9b28f108a63528fcd0c6612340e688c9135223a20b3c32300661deca7a816711260b8c17386cd1f9a18cc3868c0a82cf1b3491f88d511920c8c01983130ef653d411482f102cd0c4e3cc8a4e84531b3491f88d9121e2354464845501a200cca7a82f105ea162c18982292a46060c34e87b907ea4a5c40943138952283217ac6a5039a01ecabe97850952060c6e642f185e21b347e686330e1a3252178c6cd247e235446486a5039a3f3424642e7865a10e4362956929e25904ac787cf01fe11fa09fc033008a1dec37092430202272c072813f185626543338ffe827f00cc02289cb01ca490c365810129ea0f54a7c830530ae04fc69882df19f230ec2768cf685bf1f8415781cd1872219c62242af919a22bc55e413f806610e4a7a810107aa53e4c2b83052fb6272c92182af05be04fc2dc42df8192314463e83c101a622147c2413f82020b7c2c7813f09da365a09fd57d119226a409f42df89da3832157c2af09521592157d23f2322269cc2b858b027f18cc374404580660bfc0198045027e0c1492180150646096416f82af0d4a0d6445b8a690f410abe182825924861b2c00a84750d020abc2c5835905de0f4c3c442df8066011409f830504b2490c365801506460f54157858b05be06ec14d42df8b161a9406042af860a096492186cb002a26dc23a88bb0b16034c91f845505162dac50688d923222adc5a988f10152243c4d387b900e60b5491d847f045a1a243498827028253542b092950c6623a418387db1ea61e2212cc54f09de29a447041ed8b160dc209fc03305fe04fa0ddc63304f104fe0198307006603940f68045037604fc00a952304b2277c23a834111aa2324abe829b9102367212cc7b90d9a48fc22a80d111b2464448789a7252e1fec47486290faa17c209fc323141e0b7c15d8881027d07b601980450a9e0bfc2778a69060a238209fcd450d3e36d205bc28b01aa162c47489a7121209e461f82c7186d011601982ff008902861738358808b00cc21b80e503760a6c02297db24860054365813f01421e8431a8149016e0d940a9c9a11179028691f88d70976054c05086c3247e236448780d108aa00cc21b8323116e1f8c105828b0b16) (ReplayFast.packedGroup 6 0xde4493890f2892033401687b9252e36fa09fc0b700de002c09f80b7024a38720a1c7e7028504fe09f80b700df4b9c9ce936700de066404e91c8827f02dc09f800b089a0c8cb7d812525ce4e7436f84691ce2051406788231336249c487887b019a00b43dc92971bb904fe05b800b024a0594747412d836e10ac42d830d080a606a061c93b23225c9a05bc0b7110604b4a8980c2825b030c28180b710be0c8c355881901ca1cbc803404f81a2013a095c6d7265a118c43e92b10a8e54640e9411b88aa034435c932d0afe29d2061c0c300160c8c05b83052c82217cbe3811b19f634cc67486a905165d6469686c323ba4e24054810d236226144c48905113625d41838cd48237002cb208323016e217c40c97c7060a54cc08d800b1c2a54f4735411b81a610dc19180e5060e604480889d5022f002c08b40c3801602dc3ff8e011a3a115406881b710b6046c6df812b1d0e04a40ec9563080e02a4072812d1202245cbf380c3027e25d41868fe91ae20f5c72a412d801638046df828b2eb23a0422a80d10da22354485981b03d20b5472a8145045a04b209fc28b0856216c48085588257002c3ff8e011b7e0a2cbac8e810d86115406886d1036e167c354862f13aa3954231812b11aa242c4c681e9252e0b540a287b9045a04b40868a7b10f220842b785f6825b1b0c8c08409072e0f5c184412b8c5e1aa42cf828b0ffe10ac42d8901130228e4bf39687236216f43c583290a421214b5a82a68237002c05b811b24023a1a08dc00b0882347436881b70b3e1aa4317811b12ee4634740812b021a148c53d412b8016380468e80d113aa395423186d123021a24bb597b88237002c31786a90b3e1ffc4c089e32d0e46c42de84e9021a14bcb4d8e80818318bc2e040b7816e046c67e80c10d723f346fb89b7265a4d9c2cc95e701ca034c1218e0a8237046c060c00b016e38740058cfb1f9a0a5c6fa40b7818202dc09586b9083e0c8c2f583bd026e540c99693671a5e166432e85631a4e34d42008819095a200c0964137889a5a4cb32412d890e4552095c0b702370c8c27940b780160304226841f016e046c69d40b78182002c09598e32b3e33a4696956929e202d43f9878b2ad6240c4c1800b29de552c05b8d328257113420f811bacca464449d93bc822f205c6d940c39202045a060c0c1018610dca7a945f0235030e00580c10186540c74740c3ab3e0306060843728be030c08dc00b2c82544c69d8e1d1d5e39c4087c0d113a9030e060843728be06f4ab494f1239e552ca1c82b88183002c19180c11d1e347c7018e8301a24d9c32e866125323a2440c8e7b0802121c23c40c1864653c43c598e329de473c05484f300163a047008e871b7e161429186a7084e0a2c29f40b7821a23ba053c07d1ea9028e1e1975281432324214988503fe043a022c40b014d00ce2278526801b0354378400b910e002c00680a1006633fc022972d06360ad44a780a305f206ba051c03301460284005800d19fe011418d82b5249e5cb4387858f0c4e18644a786210dd20d944d389a9016e638c11e40b792d60034050803319fe493c68c821918810116005800d014218f2006c0a10066003419680450f32299c54b87af0f6a0ad4344869d2aba028c05b812b0f8621dc3ab87dd0afe030205bc359023501162c58137001a02dcb0b86970c4e1224927972d1042553c05082b5018618cc02288871b55030e05082b50c661b340ef80a104f2221c52a40b7814204dc34b82b5001a02dc09f811b016a030ca78878b0c660dc2061c0b7026e162c0508697056a030c096413f8b160034acf812d016e028409b869701860ad2096c0a1006604b209bc00d014200cc05181bb2e5a493c18d8627026e0b5c09f8127140a02a40ee8a0c827f028409f81dd8b1e22e44438458827f615c5189191134e1b3409f86e90576169a0ddc033014628c446a88c9001a028405b8b6b2afa046cacf812d910e321208dc0a10066233a05bc0a10066221c6cf400d801a0be400680330146162c0508a3110d21b3408d822b231a02dc20a411ba322269c0968868801b00cc050876709120034aae86970d12162c08d91a501420ad436681bb0455046e443881e801b162c0508033014628c48c889a70ece003424486cd023608ac093843d141a02a4b3981dd0d3a1b0c374841516d6169a08dc0a10066028c5189191134e1d9c09b86cd0259030e36681ba816f1a8406040a18066002c05b80c3014253d4c71889329e20b9c17186cb0f1606e408d8bb505a6340a08dd4f50b161dec17a8c0108a6053435086332215030ea9f877c814311d400580331512030c0198a7901a6046c05196170d2e208405080148237162c061803314f21b3417783071515030e14e80b7086e002c22e803329f254cc54483df05fe604454597610146039414580d12e7a5af47f98ff511521f5c12689f901e502de01980c329ea046c05b8489173a0c1417f8bd714d2028a05bc00b018653d401982510636493cc05862712b2227cc2b8137014602dc2d382310fc20c4a05bd85704b202dc88182af2ae5096615d858b027d0946005803304a209641828cda84b30944019898f018653d4019858b04b218cc4348da51b46176ca914259946246444d386cd07ea1a542b689c884a3002c061843929ea00cc1288c3d1a0629a4a3c80a30f16))) (q (q (ReplayFast.packedGroup 6 0x24e36b86f701261bd20d8c6b9234a01120d7c423268e5d8a0d5d81d04c506960d28c4f016a315a0d2c0b12bad0586431974e82bf1ae43e241558bde17d4000410b82ae0b8cac4810b2b0504a6128827880c3018468287fd1a1101863ff879080af015c03040bb8d72055c038d4a905c501864069145228e210c8be40578fe620d48a29179109e4522022c15705c606bc010c021008a043c0ab82e32486015c030815f05060aba030c28507c50116010815705c6043c02b80450016490cbd2806105020f8a030c00b052d015e0108779047900860b0802102ae0b8c921827f07c50086010815705c6015c022c12906fa558c3299575008a1e5202bc00b021e5f1c40c802102c207fc0ab82e316ca490c1f1806102aa015c36196d9008a04340cb826900e2076c20393030faa096405d407180161b0c36d955d24865f1c40c81bd017e039405d825900e223043ea8613292102ee0058e791c72349472e92b51369015e0ab82e303fe043c5b2805680c307fc08781611032055c1718b6524860f8c36d955d037a06940cf80570d865b649c1918101ca02ec204840708162a5443d82270c1a18143d48071260a099c3a340578db655740304045adb206ac9c180bb0c0500860ab82e300421afc2d281d92aea126402b402182c2055c17181b102ae0b8c32c8155021e07fc5b286db2aba039403096d90b2a1d8436180bf004201140ed406180165f1c40c80e5036605f403081d28367002c6df8e8f1d02259470041b18116490c1f1416182ae0b8c0b081b30362057e35f81290b4a558c32985e10cca17e40d6815f017d06c6005810f2f8e20640ab81b105c506ce0b0808b04790586087815705c60584329800b2f8e20640d8d2432f4a42fa0b0c00b021e055c17181b10366058409497a510325f1c8a3885122850ae60b0839c855f002c114829790325f1c85f42798016117c6bc410f82ae0b8c08791ce84b3096413c8f7f09be3de213cc4e509c245ca12ccf7d22ee138c8b8425194561d64128871709ae4572128c4e330c9090e0058e2f10063a1a11ec1ff02ae0b8c34b8308821f1b6c1ad810e846b002c6df97ef1c5d08c60058a28845b002cbf64227a992089a115d6b30c4908a600589c31c5e0f046b8421b801639e41de8e38843308646c387ff1abd08663fe88031ac5055608e8155035507fe182804f82ae0b8c02781af8cae1b54c75404f85f2002c220815705c607648c698e32f8e20645b281af03a6013c0be41dd8016393473880c31541074e005974a8377002c7268e711b1a107c2b341af8016490cbd286db1c0238bc7478e811a3a3954068885b085606dc22a830d0a461614b3d961513da235446b8821111e2494166417d8016220c69d4157805a554405b414d8016220c68e411b908a45e204dc66131f500b60168a370016026c016811b1c46053417f8e2e829b002c4418e4d024a567c17c955d1a0e39046d386c7029a02d42c282288237002c04d802d05fe38bc441811b1c99026e01682ff0135032eb3596492f21026e04d88830195049e32f80268137002c065885f0ffe00b42f5809b1b7e0bf46b883c10416049c0a18e8102ae002c15f8e79095a18dc3b6831501021624275893911f9055e40c909c828710ac35687932eb20ff43ad4127801636fc94a82232a164f5ca349475255600140938e81302e574c2ca8663242a172473c41278f2602d47f2410f8d8a06f4ab494f12b1e152c0a140cb805a218c04d800b024e043c0168445126a032cab441278016049c69d8e8f1bba04ae22783bd157d049e016811b888a1b144cf410f9ce23f3469d409b85f200b604d9513005a026c05c95511bc216fc4418dec8173026ca89809b00de02e404d9551005a16fc08788832aa233fc70f80d113aa140c715410f9c62342471283b102ad02e60878883021e026caa8802d0172540c71440b9aaa202e44b28d9e8173554435c85eb088202e48c5920123020044095410f813655442df802d1a121b44b3288d9115e540caa885bf1c86043c4198da8821f55442df8d09231602a408d409b805a026c05b89d88137026c0b2809b273a4b9c08793c92a3e08d40be410f8016043c0169666821f002c016809b024a1b7c23497071c99026e005802d021e049c04d964108ba54bc723409b8016026c00581af2c82391caa78eae835f06bc05b800b1c46341cbd2815790460fbc09b4127aa66002c093802d0137026c0059666824f00b409380b702ad043e01681bb021e00b409388832a66002c6df8e2f05161ff41794127805a06f40e9843d024e0c5c7b283d127764f24923951f0436279a0e9c00b1b4e341c72696652b3e23644258e40835f002c747954f1c5d043e01681af03a6220c0878301016e002c7118d07069a35820e9c00b10be16bc23181d3110654cc71741d38882049c18b83d106be0f74b798399305a5bf4a0741bb816e002c711821f1a0d043e0058d1d021e39520d7c00b005a026c0abc00b31c6393205bc00b013500b605b806f005904fe9bc81f30217101cb58402d801606bc0dd8323027e02dc9ce86df08d200b46cd81571c2a558c085817c82af002c42d85af100a1aa40ab8e112eb253cc20188f2805b11a436f802d289106eeb7d80b6835f06bc441813e835f002c05b83232df64b9c9ce81650dbe11a472a8145019e5e94228830d1046) (ReplayFast.packedGroup 6 0x242448b88af05b614dc1fe8c690262004c63641f3876630e423483650db206fca4c958303ea07cc0a89639019a51243ae9519105e220c3f28c7315621adc54c43b38b0231cc1d98c63249e189c18d8c6d18ca087c63743b38766319c227841f077a27a22c0c3b31106319a1d9c1df0b0216741d98b9a8b3b0d942c0952903d116061b2947f0b010ece6378c392f66235c25d814906ca0ecc63383c92da631a436b8a3725423184c1f8136876730e463797b311b2225c069836503d21b5c2a180130f7229920f4c36518da0ecc2ce8c39146e07a22cec365013631a4637862f3146079422d9499028a31aca978c650d4e318c411896d12fe262c50343b398de31b41d98b9a8b031a540f4cc6106ca1a645cd81e9144631ca0f4cc6d0ffa1aa41b2809b18d2190c22a81b70dae54fc2a1950318c61ee463580d90da61604291857912ee25f44c0968711ba25b4ad8859d03d231bc08681450cae188c9af861e8d33318463683650a860ecca8187b918de31ac29189ed0afe16045738c688d2b28dc1b243b386ca0ecca818c6a87671b3c2cf8365144631cc354885b294620842a187b9146e318429183b3125e25dca4e43b38d9e167c3228365036e30e4c5181450bf6264444b949c830b0bfc0c24347876a105215cc2f302ca0e62156c42d29fa0ab2113c8cd1196241448c83b2830b0c1c1828185086e0ae41a3818529f2061421b82b928be15ec4ec830d060e0f741d383050b7a109c10581650b72114c0ab82d32c82149c0db81bd08de00fc2d185ef10b61aa453f88b505ae0a24361822708364e2438194528d0310dcc089641211e00fc40c85ef21390ae60c281650b720c142de8437060e0f742d3807d016e2764c08820b1e761994b9f80d31fe5061618285bd060e0f7416a842d016206142d383cb016e27641058111148e071c16b88cb29ea246415c85a2830b02dc18285bd05aa02c418383dd13b2082c1e097f5140611c41ea85270af606142d194f52fee03247ce4409a8be0f542048806830b0c341e085bd04160b5421686b10ffe06143ad814312361e2c16b88fb06920c5413c432f82225ebc197467db20256d4957467b85aa0f742d3807d016e276408883bf0ce340ec79f92612ef10b3e44280b118f905ee22a80d113c25992094ced11d6605ec769410fa8725094167403fa9ea043c530803e821f552ca7a84370d8a21bc9da810f10e21e7402081bd2b3a473cc3793af02ea0f9c4d78381011e1f6428f8128807f10dc362886f2916518c01f986f2fba26bc0ab86f30daa0b8a332c039006e62aa32cc0d507b9194e317853e8bf3199c4fd84778bde11da197c30d02225efa15cc7ff0105090e27780d913b108a632682290cca13a2114c0b7045108ee4648423036a02c4b28857708e908a612182290042194c2fc82fd0cb20e0c15c842301aa0cbc181823a865f23fc46388a901620a2cb289629054e071c07b832f0afe11fc50c8474848719c492182b5045217e417e865923225994b7d824285730ef42464243877a13ba11dc3bd091d08a633896fb0ce202dc010835f08f208a41d184eb0cf61fbc15c882d048614bc11d80012f0a0b3442188c708aa03445cb91910cee079a33dc671016e0084275835f08f208a428784ed0da214bc17e8101059a12a491f88d51192594418184048ce302dc2ed4665877a02dc2444659877a2762329c3bd065119361e483c3016e11e2324c62b0b1d191e209888308091906222863f910613a231ec37111060df231ac2cd045e1562319c8830b2118ae441835e8c434dbc16646198a1600f4253458b89b2251c4cb858a8c1b281cac296348c0b034422a95732de24a5a005c00b2db5180e00597ba8bf3002c4e145f7801628222fac00b13e10ade00582b684bb002c12e45f380161fc22f8c00b265517be00597c68bbb002cbcb45db80165e922ecc00b2881175600596b88b8f002c48f45c180162f0a2dfc00b17c916f60058d9a8b73002c67d45a780162fda2d1c00b1c3916460058ea88b1f002c661458b801619322c1c00b1d5515ee0058df48adf002c64c456d8016388a2b3c00b1cc915960058e5c8ab3002c72a4557801639c22a7c00b1d2d152e0058ea08a8f002c699453f801630b229cc00b1cd514be0058e868a4f002c70a452580163762290c00b1d35144e0058cbe8a1f002c745450d80163492281c00b189513ee0058d2c89e7002c68844ef8016341a275c00b1a3913a60058c188953002c747449f80163a0224cc00b1cf1123e0058da6891b002c72044898016300a23fc00b1c8d11e60058e2e88eb002c72644678016287222fc00b181911660058baa888b002c61a44358016308220ac00b1b65104e0058ddc8823002c674440b80163742202c00b1b7d0fee0058dd687eb002c5e943ef801636221efc00b1ac10f760058d54873b002c6a14399801633521cbc00b1ad10df60058d7086e3002c6c64365801631c21afc00b19490d660058cae869b002c65b432980163232189c00b19750bd60058d8485e7002c62e42f180163602173c00b1af10b5e0058e1085ab002c64042d380163862166c00b1c010aee0058d3a855f002c74f429780163a4a142c00b1c7109e60058e0884cf002c6e44259885a297211ec3af028e113c068843483b7329c0598e82803b0014008801d04ad07662c285891951)) (q (ReplayFast.packedGroup 6 0x1a940b480c90fe62ac2046c179016e02342ac835f08f20ea4088830307c216d41be408d8f5e02dc046832909de15b41d7844b035e227423f408d85f2292c3ef893d1192245c54b8a670f6a1fcc35e868d0c060232135c12509d5015605e807b00aa1ebca788179016e0f9418182f901aa19ea02ac0cf017a01ec01781790cbe02dc2ec83e504d6015409e903b0c061c3a135c1790bb202dc1f28edb1dbe033c378807f1e7e025417e826b214216cc202848f082a16f4525822d08da0b2c55245b382f2176405b83e51dbe1c342ac835f08f20b34228830d085a04442d9470d82f2176405b83e51db63b7c386870fa73a13ba386ca4b0df615bc05883648df71e8c14f82d48de30d6424c825d0aca0a7c133405580aa3cfc07580ef1f4242d42ca80c880ab02dc067805527ae5cc484793ad320e08c202ac4bd0b5e033c124877904ea09ac85c908f21421c943a6876f00aa26fc85e91eb0faa58349d690b1092a032232fd5690fe6049432f467181aa0b3232fc41109d613cc2ea84212a9602dc0868a1f09dd06ee35486e9081502f603d802f057612a405b8557075e0334a2488630f7220842d180d503760c0c1d0841280f700bc03d80bd057516ce0da80b105165e7a05ec557060a104c05b847510c60334a24939d25ce168c3dc8821019e05142289723124e243c94b407b816e0c14017807b06d202f427981650add0da62088165026102f6017807b040a53d40e780bc840b13bc0b28328839f1ba405a816509f502f603d802f29ea02f40b280c9039e0a2c0c241cf82ca109c1d4830d02f208143c5988f2a621fcc35e813d0c063af419c8ebf122a521c0e74205884e0814ab08184840b53d40b2834d120e226441981cf90c60b5205ed4f505fe081203dc02f29ea06d40e280c9039e104427784f309f6440c216807b05fe3b1446380bd0b71073ea7a81cf0ace15b420a807b119a22bc4198184839f0714a7a81cf091e102c03d86a90d5e2334465896f123205a43f9988f0f16538a0e7c36929ea1234ad588cd115e53d42468833039d0da621694f5038a1ba4064843902f20c341d48111038e232c48c83390fe621bc35e890c840b104428184ef09e613ec2dc828b016a109ca7895692a960c341d4878b0fe60434a75402f805e08141838179016e0f9cb2342058aae02dc23a845d0da60814410887b0db6208c162402f805e0da2137c179038a0444137416d81625ed2017c14702f216cc2ec81df016e00bc1f2816d0c63034c7fb45b382f2077c34b8171016e00ba1b4c1790ab2155c05b856d07ca16cc51f8369082916ce05b856d0776077c2d9857a85531e3c1544577836a107c2bb45b580fa19c22bbc0b10aed16ce068970a89c302dc03d8478899f5d3cb8f43dd816e1a6219bc4cf0b6613843188f70862b16d44f78e6286270c4c1e183c107e90c4e1ef83cb09110aae0c492c0844f02dc23a84a910c60aec11497fa804f08a4022802708f20ca4b1d844f089a13bc0e7c86313b1009e11380450452073c1ee82f3016a1fcc40187ff0626163c01386bd05561e2c4354227808a08a40e783dd05e6082c21381430b1e089c4818901123224f418a4027920224f44818919008a08a40e783dd05e6082c2138027062b0cdc1fb962a804f240c47c80450452073c1ee852d053a032405a804505e6082c14e831506b2197c01388471f6d089e0228229039e0f74179820b084e02d415582a70f160fe419f893d122e540440183130d7a089a1eec02b2c76113c226839910c60f720e7c04506be1abc0e786f1120d073e14e8045046a02d4114835f0d5e073c08c852f06fa109c15582a72f221e2c1fe84a90d7a1abc2138227066e2474378d1892ae5089e3f9886a839f109c11381ce8dd302d4058834c8dcf0a7435480b119511b8618192948d9b191470343758d520dd40588c9e8d971dcc3fa46c9a6b21bca2a9c2490aa51b1e1d783bb0ad91ab614287ff055d1aae089847e8d5302cc05a81308d4b156416684051d8a02f2351c9d905aa5e1429346a1aa9e01122c5c5b70b151a7e18183e28d3311e41af855900b614ba346c68d0add072e21197330396123408c854a8d2b46ec550468dae66159a23dc47b2b4a1e6a343c2f301660bc21e7c3cf31b91676226859c8c5f1ecc317424f849e3ca480b824d201d093e3438f23049e3c82343c25b148118c62d984c91ef518be24b929c8b67133c27084df098e3dca270c4e309c216ca267ca2d308a139426791668c4713f49b6461f8d164faa306c3c90d0d01261f4804907d51606203974288fb16043188b7908f914ce897913f0a663f2a2dac9ef028e34aa2cec44f198d1606318858109ae12fc7b945819eda132c8a84571a56e4dcc51d45378baa0b3422a84ea8047534c2519199004510f634692fa87670f0cc0943ad8222622a1b2c4230b690b6e22583ac831f063c337857085371b5432b9442842710f4a31815f273a084c97341f382220a6c8d3413186ca0ecc61c86d903e6004c098859915cd04c60f4813083e70d9409883b3187211a40f98b9b2b0658e40f441f382f20d9409894a3076630e4c51933918d2590c06788210a861ee40a28a3703ca05840ac860d18de1844a3f86f709461f442e4413198ce0ecc61c80cd0f7207cc5cd83650db2220c63987c70a0e3184631844d01aa1f7c49d893d1282) (ReplayFast.packedGroup 6 0x112c1db83590db207a465886b70dea04c4b15893d122e24cc643843f10e21f3406641e9910632741ac854305ba07a4175c7d501250b7606c835883d307a4654950306b107a61ac81e91886220c64e85430f7228dc8da8c7a83d30d644418c9d1356628a0ecd243047a0b6a06cc6d7146e31ec06c8c43037e52645b2939d25ce5124066963905b6540c65680cf0dc605140a888210f7232ac2288ca90d9e54642cf86a70a461a6c35b8cb110b607a419a81d912ee225c49783ff07e6100c16e41e9995a58e4655859f0c5217ec4c688830ffa278c64e94f3060a07a206cc36505b60cc45868ca9146e31ec9b780d911b232c445782ea8663195c32e833086cb28dc63d86d72486285465687b90da24dbc46c8897066a1974655859f06ca540c6544365a6de236445788dd036e0bac3fb8cb0866b28dc63d8b0d293a32a206cc4550da603640f391911276235c8f088d9112e23544b58335161a32a4bdc966b0f7231a42a18c9d084a24c41818c54866b195c32e8cad2d7632aa198ccab043e32b2175d49f106604c2027d551009d0b6e16d8e4f0aca0bac5118e5e85d70b6c727856505d6544c649432f8a4627b2175c4310aca0bac72c961b119a241419782db1c9e12e419a42eb85b6393c2b282eb1a1a150c3dc8331066b0c146d643318d621594302832f946e37c2175c1e50ac90b6e17582da83d707ac0f842eb8aca1adc2358a671b5a10841978c9305d6049460489d70a8a34345288e5a865f159435b8a671b5a28dc6f8828b23420cbc72c963b067a53b4710432f8aca165c2b2954d05b50bae0d8856485b7220c72f42cb894a62c4251429f838a09148d38e3a8503061444182cc84ef0dc41e0847484d710a41984261ac66231c48489211635094e17983df03920bc2047c1c703763e02032c0d304610156209858f0b220dc41058a4680a315bc11782d4805f4b9c032939c805300bc02a802900830adcb9682b70082567c22c4041856e53d4274845f09120e94186841f08961eb40da846d127a0f9485d8edf111e01042df80b10f460a84bfa82fd0b4d01063da82b680530154014805100820c1402a802900a202dc02081ff011e039e073847908460ca2073c41f08520d7a047c02900aa014405b804103fe023c0738567093e0d34246844b0f1a286c2a540e78052014402a80b7008207fc04780e70ada11e4194973323760b6a073c0550052014402080b703fe023c17c85f104a6039c17c82d506be094c16d847b127620848c8835f2e4e512428142538ab21a342bd88c9127a1e6a073c0b32c36233446488af127a0b6c82082cc811f17c41ef839705e20bcc1be86952c35010605b804107be0e741788027030a039c1ce828b05e2109c1cb82eb05e611441cc96af2c35010605b8041011e17c41f180bc812f1234013848e811f02dc02081bb019210e417f81852fee3e7404782611f3d023e174952d012e08c2020c0450082023c17f8b2f007e003c11f825284c308bc121c1170ad90776153948711fd014602a802900a21b04a7a80b70be225c45588a6707c61074a3a908f046a08c42ea89e882cf03940e38ff680f75c9c1cc402980aa01ec014805192e2101cac1867f11d900a617e807b00aa53d407281c7049200bc1148ff7050209cc13f826920023fcc78f8ff50e9a014401484e31ffa12f402a94f5045203940e3802f12e2101c0b341c781a603542dc416784923fdc140827304fe09a43ea90011fe63c7c7fa887d10f21d340288617005213447fd407b80aa059c03d830702d20bf418180e50bba02dc0dd8ec51f02034c121867109e610443d185b882d30c0c0644167860e1a82014c0292592633205ec0c903763e82046c4eb08f20d7cc0f852e80f70154183807b06460114046849f07ba0d7c05984e1119a25bcbd8878b113902361148863019a1ee40468567069a0b5c02d80d50a960e8435e87a508150236431808d06061aa2046c08d0ade15ec357858501aa0732046d449104216141b5876515d101ee18380b7091a11e4022832901665ccc4668863115e41044ec4055805e111402a807b011a028e05b8474811b155c2548323008a163c1b5893d0606104c11d82fd0b4501ee1838055805e111402a953f005e111403d847480ef10a418683b52f8a0cd4130825f10021dac03b852880f7155c186805506e20ed41828413084e082c03d82c502ae208c2c780b1011a168c4319545057502363059741120a249a03dc45d0db61a5ca91887b0b461ee4410816680ab0dc42ab83b50952015420980b708ea01ec0ee82ba80f70dc417c85570b465c6c23d4055853a0dc42ab83b5016e11d402283e30416163c05897f4805f02f403d802f00aa02343628a6704d6028c1dd80b702f20f94acf82771fed028e05b812509dd023605e807b005e02dc046816901460ca4277848f0ada0ebc22581af2c7611fc33f848c814705a405184f30ade1054058836510c6292a051c169014604c4281829f0c0619fc1dd8179016e03243748fa11d8a3b040e383e0853f04c41b5893d122e0c3422583bb016e08b44ee83350fe6082c1798ab101921ba47628ec1038f0bf437d40a382d20dac49f84bb127a232422583bb053e0d9408881af2e6602a41fd840b0f5a5b9405186f082d302dc2ac840506be11e421381b50162044419781c7046a231c46582fd1232))))) (q (q (q (ReplayFast.packedGroup 6 0x5c42f385e3301602540948edc83cb4b640f0c597257505b6511813881af04e4511822503ca035c463813903d2528c410816d1a0228dcc058cf301ca333404a80d5079601f45358f25079a0b6a0b6c1e102da231c8c880152f6607920f0c1e10b7604e20f0c1e5027207a437b866924860b6c1db94a30c2218a411280d7119612ec0f08d231a02076406c811330165e0c66641e1919612ec463919108a6051c0f0907501de0642112c13903e3628c4d5854303d20baa0f2c13903d20adc0f281e9177607a4463919103e2307c921834105b507c609c81e9044905b6a3f813881af04e40b6947f01ae217c09c88c7232207a400a81f1056e07945dd8225acca28dc5f741f183b2036408880d70d6210a44658895123212ec09c87ff078618ec192833b1112064ca5181451042628c42c825b060e33320b6c139064607a40ec813d048a035c42f88190ffe412206bc139064607a40ec80d7048a04f40b6881914da41220b6c32303d2076409e8139048a04e4a4f816c81af04e451180d682db53d40ec836501923e3206bc1390d66076406c88cb0976231c8c881e9184604441e180d70db2628c8e886f281af04e46938a3701ad04e60f4843503b2036405b8285022210a40f882db2486148409c850d060a5ecc0b68266827307c416d92430a421b3c0f4843503b2036405b828502225124431866b2c1220841e184ed151a153c0a281012c220abcbe5816103e604e417383d320ad07c60f4843503b2036405b828502220d9c1d4830d005209ac42f86ac83d307a40f883052a7e36820f4c1e906460894a3f829b0cae550440c86f721de214487a87d10a8508960f8822503d2076406c82dd060a33846e38dc51f9a197416d86f72a6a15fc2cb8dcb01a615046e142dd83b2036427683051b8d08960f481d901b258f418294992c72371c16d84831b8907c60f882ff060e07a40ec80d9066208946bb82dd09da58e46ba422583b2036405881f10782082c0f4833106460c1c14e81d92fea0f54a5195032d4203241128f9c85bb076406c8d4d199a35dc058845501a21b442768a751aea15fca9341f185fe0c1c0f481f106620b74a9f8d5a86630a740ec86d50cae58b437b86e701921f6c34742ddaa7e076406c842d1bc6340471b80b12cca115414580d111aa236448088af2ed107c60f4845b2c7a07c40f296392a5e38ec7198a6d2dc2378a12ec4532d2d07a60ec80d903d202dc12e80b1052e0abcb2888cd1196241448c86ad12ea0c1c173429790be10e4a2f802883b30a5ca898297060e0a5c17f829704ba0b9c1e080b703b207fc16e868083b30764173843500fa025405b825d0d86463454e8f3b05bb082c13342a3ac820a8a14bc1cb0932540c0ecc1d903960a5c73982dd1bf2161429186d72c3201bc43e87831a290b7651b81d8852f544c0ec41e9860a099a0ecc1cb093206140e5849902ca143414b825d01a20c1c18282e704ce082c05a842705162594153802911fe115cb9e41cb83b2540c0e541d988d6072c0f480d903620adc0ec83c900de3484a6d83f919e6072ca4f94f119c21e2c210828b016a577c31241d988d6072c0f480d903620adc1e483f9089e076415a888330ee464449d962b06b261dc46c890f03961b5c22780d1047a04dc16d83f12dbe28520ecc2b707f2072c2a281d907f907a61fc81cb03d20b6c16e83352486220c74a833102023484a4c8668866b0b740f482db0846072cb998335119224f41c183ff089a11b41e483bd056e52643138d0087ff0fe40e58cf302025264921866887070fe41c142dd83d20b6c1fc82dd07fe0e0e1c183fc87ff072c36b8463297a1f5443e42dd83d20b6c0e586d708c621f44418e950faa52f20f4c42308960ec4236893d11925ccc0f488831d2907a6211844b076207a4236893d11925ccc0e582dd07f2217ca5e83310faa033469041e987620fe40e58e052e662324441893d1c165cd40f442dd8762112c21181cb08da24f4464973305ba0adc32e8e91110658a474a949f1b850b76211844b076211b449e88c92e66072c49d8921121211ac1ff823d1d22348432780cd056a1ee416e8ae287ff0f240d743fd9106382a1fcca3703950cf6b1d83f9067909e649d833e8397072c10dc8830051072e05b846b039601140dc83fc8397097406c81cb11060abc01481010a9a153a0e5c883055e099c06c827908d6110c12e841f016e299c4b8821b0d3a1af49a381ca84f31134227827910c6143208dc3ff108e20c408d43ff87fe45f441d917687ff20e4428917a87fb220c15740d7a6de382a037c06f01ad0916086948b048906ae73981ab1a290fce3548cb3016237321e2c3df05e62bbc17a43af875e0f141df8478875f0df41dd83de86d70dac22c8489023214fa1b5c6030d560ca21b2c6e72b750d666c9949f1c150cd6211844f2d2d0cc6211846b052e3a5470280d10dae527c6e1828b06620b6c9218a15056a1ee40bd4331889e0ec433c965e85bb0ff4b2c41e9a93e364a06cc35903d232c406c8a23193903660f48cb106b203641d883bd05b616c464340d981b2310c0f48cb106b228dca4f8c7b0dca04c206cc35901b20d640f48cb10db21adc37982dd05b65644080866885bb0d6436c81e919621adc37981eb1746327416e8cab249e193c6438cad104613c216ec35903d232c45d18c9d293e) (q (ReplayFast.packedGroup 6 0x598c202817f01c2127c05987f9066105560aa93a3246909e61e883d5008a0d7c0d381a10fde0d3c416852f279a046451341fb844e168a061c02d07a20f5402283a3033607ec06182438a06031c227919104f1030e1d1819b005a0f441ea81fb1106030c15d829707ee5edc121429791060aec3c682438202151a061c44f01860cfa0fdc04506fa4b9c1cc807b089e4644441825312760dc4b1587b50739027e0169243005a0f5415a83d1008a069c0d0809f06fa0cd41af8479079a410c27690eb0a5e2cc484a810106660aac877409f879a07ec04f888302020dc204fc463066a027c87582ab0fa617943a8887883f70f3423b809f07be0bd440183c4813f0cd487587db0fa6083a032c3d9079a160a016c09f07b60c149eb806503f600b417f81852d062702032c02d03f6061411782ff2d060f6c182819b25ce019491941fb8436156418283db04864f5c0d383db212a20ec4238851052e000484e8419212d031eb938502805b00b404fc0b707c500b60cd83db07be17dc016802905e60c141ce8427072e216c35892e70732114c0fd8184805b0f6c1ef83050336069c0d081bd086e62ac332802d27120b8c361868530de031cc00809f1f1510fe25e876e887312f42454435897a1242214c4bd095d035e26d80d68807137406b43ff89b2035a040c08101ad0ff62c680d687f3162406b43d98c86035a1e9c4d701ad0f3e26a80d6879b18dc06b43b589a2035a1d9c4cd01ad0eb626580d6874b132406b4383898e035a1bdc4c501ad0de626180d686cb130406b4359897e035a1a5c4e501ad0d2627180d6866f137c06b43358eda035a198d73309c104b6229812c803b110400e4107820e12020a1d5e502850c960bc87c0859317142a2402d864600b205cc2c901710c5e30a849a86171cdc30c43018b2a1c2a17bc34b14690afe15f834885d7004451242e7856a288c00a42e589a6035a130c4eb08f21564274835f0da609820f2c6c703c90b7696785a50c390b6e7a490e101de40020aac15531e50b4606980d5198d0b3e36a86c880ff01fc06b42afac6a035a14fc2cf0d52365214dc4a909d65874142d2f50c4107a680c81e926d63e12128c2510a3e035a135c5352e41099e30781ce84c712b406b426188a6051c1d642458c76490c292405580520c140e280bd07a6015410f42258c76222210fc21f060a02dc247822508ea02c410f824507be01f4a3d80d503090916183821e844b02dc24780b1043e217c21c94f500521234bed86af0b0a0f7c8c79572843f071405b80e7043e13bc23c8229073d087e05b8479038a039c1e492e7028a29f423f88830052040423a420181ae01fc14e80b7038a05e408882011e5e4d8c78a420185ca3e34b9d932483e704c41ce848f082607cc2df41f183e20f2c1e383b5180d07c63068bca83d303bc0768f1883cb117c1d2848883c3147419b80d683b314cc7e385311f91073e28c847d01ad072e2e480d68357121c06b414d8bfe19dc2fe4143a3b60112041c14d057500fe1c483070396104416484ef08ae0e64118803f0576109c22b843703565d04481891908e6517c1d185c10ffe050c04189a509f500fe01f979c83970bfc2dc41ab815247740e7416d882a0e74551848e80bb01747fb40d98c96035e0e580d72c3205b473b81d901b2078473d843109321b5c51b887b10fa490c6fc88210f720b6c22880d5035639cc586864f0cae39d460888bf04c2231c6b58909252e0c0c6db41ab81ae072c24c8a371bf203540ec80d903c20b4473d416d81ae072c24c86d70356257c0b681d901b2035c0e581e11cf610c4b0d88c713a6126451b96951bf106ae16d816d03b2036406b81cb03c239ec218849903563454b0d88c713a628dc0668df90d9e1caa0d5c1cb01ae076406c81e11cf605b429681df035505b60e580d702da39ca0f0c1d901b2072c06b81e11ce61abc24c81e5249e389c0f486290cba193c6088e7713e6040416d41e58396035c73a81f103ca389a0f8c1cb01ae1264100846308d20b6c68a821f063639da0f4c1cb01ae591424c41e58396035c0ec80d900b613b416d92431ced07860e580d702db540c24c413988b61b6479b964331460bfc1c4935481af04e40f881391446035a094c1110765035e0f280d703b203640b6838d022209646e5812905ee382a094c1e501ae076406c816d071a4f8c3578e952f0a3a641e18111025204e422a981303c23a720b6c16d03b2036406b8e3b027207a414f82250c52193c71b81e5025205240b681d901b2035cb0e80b11b425ecc46b84bb12ba0c046ad422582da076406c80d71c76098c7198b0d027107960f4813903b2036406b8a2318465944122416d8272288c0b6812903b2036406b81e5234e04342198139044a0b6c18b83cd2de6528a112c1d901b2035c0f48225183a58a4122c30517b9089622981d901b2035c0f291a7021a10cc09c9633028e0edca51965110423714369924111ae12ec492837906f60c2cb7983d91aea251411782f70d99079606b81e903b203646118e990ab60c146e5416d8272150c3599510825304e40f48bbb01ae076406c816d1a4e0e3468091a7021a58cc69194a30a861d7422e84332c3a10c4b0d80b11a4233840948317079a0f3c4139709221e333404a83cb00fa3ad2094d4a30dae07a45dd86b303ca202c41287eb0126) (ReplayFast.packedGroup 6 0xc1cb2182ff0dee06749a84031860a016c03880c905fe0c1c089808f006204e412982390d520b440d28f8325ba51643ee4239811e04e4129803102260c1402d80710d52032417f83070b320b4404a8f832a7e4f5a09cc08f0b76044c182805b00e21aa40648307027200649ee8f9c8273044c182805b00e20bfc18386a901924414074951d1f3900c6047830500b601c435480c902723c5418383050472023c9eb953f060a0c1c9eb838928ae1c0c04a859915ce00c211cc08f0272044c182805b00e21aa40648f170472094e17f83072df2026cbad423982260c1403880c9011e4d942dd9092838b3e74a32946927ae3e7c7d582551e29023e182807105fe0394064808e82270c1403880c900b60bfc183811301ca06942a18185016e0e6422a8252834b0b4435487d50b0a3e1a0bac2191299044e089815182720c1402d80710d5203241838151056e08e42cc850082a30c1406483071e2a026c01682651f4104e603e808101360ada089c305060e02dc1188071030a034402d86a901920bfcbd64071aa2602dc0c2843702ca016c18282ff060e60442c280d500e2039422a86d31fe63ff45a98a750fb602d4800825b07390306921802880e305940e28369007e2594014405b85fe03040b280e500b6035403882b7060a0c1c089807d02a2102c09c84fa82a305d4a33413980e20adc183830500b603040b2811300fa0354369936f156e0bbc46c88d70f7215a4457890f23c203cc4ad80a928ce159c22e924310f20b8c41081490c760532089cd3d02a2333a060c071056e016c1828307019204e462b8d3d034a0bc40a88ccf0db207ac6c182392ca216640098ae7119635f46bf8983022603020a8c2f12b262ada09cc307060a016c03880d5056e01f40a8813905fe039412c87e10da60bbc2bf83f9056e3c7c573926105ce07b4508425982720bfc0728305019263dc02d4139860a016c03882b702a2628c0a2830705fe590c9a8807d0192035478a82590272233446588af097603e42bf86f70c52257209cc30503d6374c1a7813100e20adc45f838d07e6368ca3f813884b30c1c03882ff060a016c15b81512c864d44064807d1e2a116c36c969903d6628c0588259320e3d1212cccb90afe0fe457380132d160fcc3fe838910323d3a0a8c40b03760d3408cc42d043e0444105834504b101c61828071081602dc246830705e2082c02d82ff01aa04640b28437302203947f9411980b603541828071081602dc2468427060e0bc4105828b03760d34ba088ff120e46444849189058e520c2b3854b2df6040492184fb2cca0052038c05b060a0bfc183807101920aac0d280d52f5a0c1c62b83050192026c17f96392c86628c0f5963d02a2116c4fe8d7d2e9e0054a9798ad04c6357408c8f928557026c17f830701020aacb2181eb2c7a116c4fe974f002a5c7c19ac2631e850aae182805b00e2032404d82ff01ca0aac3f080d507f216ec7c342ab81360aac32b85c28557016c17380d107f2098c2a185630faa409a038c6b9017201c202dc2ff030a016ca898c7c82eb05d478f405b838a016c15b830505fe0a7c0648185060e08e42cc8ae70dee3e9c15b82ab00fa3c549a886231f0215ac7d242ab8b0a353a02dc30505fe0a7c0648185060e026c1328fa107b600b41ea8f15010231446a78d491a8e1abc1fe805b039a3544b1c82d084cb214c41e88491f5600049c78fb0847305e404a807f1e2908ae17f80e482ff05fc68c8307005505fe0bf8bbf079208ac1328941115e08e4694959f055509962a38a3719ee05fc5df83c90c4a220c672949f1a6908e60bf8bbf079208ac2a386b9146e33dc0bf8bbf265a166403f966c8457151c51b8cf7089a311c211950308da15f4694417f88d6151c0d88c47045634a4b9988cd115e220c69a949f0fc205fa115d5030a8d05fe51b904119ed00ae11c8d19055633442a3949f19ca00ac694972d0b2e3414c0b820b212605fc1fc402b99a208e468c83c70a8e527c67286b70456311c19e802b0f1647b4682422b8a8e527c67280b519a208e468c83c729e21e2c1158a3719ed08e62a38239144634d211cc30519ca33441328bbf00fa151ca898a37188e08e4b314265860a33442a3809b066a020467283d92a7e34d42a38d0504160f0413288f71202245c03097912a0234a405480b10d6a050c62343d99446151a1e8c75f30e90f1631084ea869f10c42178130867f0fbc528839885a716e452882d2866726dc50a923529aa209c0a04317b20251f495742cb8eba041213cd2e7019a51249ce8317153105fe2c9954c81871fcc8ca8218805b030c0bf803d005a069c13c417f834e00b4061819b29721bdc0bf936d0fb6070a155c8831a690a5e4ab887c8387070c86a90eb06ca432213ccb0d2902128a103c03d0595070e0e183b307fe430a0e1d0d306f2431a0d0d4a902ff1a2c342947731e10556069811f84c63fea07ac0b301a6161407a88a91156464446483ed2cf5038636a86f7254613e4b9540c3813600b204fc6b315f9021634294a8805b066c97383a3005a0f441ea804501ce021423c839f09dd021601683d107aa027c02281a70336022404281a101860d7c2758279056a13b4297811f040e070c276852f0da2034c039846302aa0e14415882723f20384598850b26ee179411a86392c61038608084a90d62))) (q (ReplayFast.packedGroup 6 0x61418280a3082a5c6c2288a1281470594047805d00b60154215885b030a0bfc05180510ade114418683a7290e5f9c47a88ff1216097cba080eb12b5028e01882ff08b65b5402e805b00aa10ac42d818501620a9c47f8907290e4624a4185390d761b7c017990714662e3cb808674811f017401f805b00aa10ac42d8185060a0c1c1ce828b011e077c05382b9072e06d405881dc811f0c1c02d803f060a0e741cc818501a211540db828b00ba0154215832310b600c4a7a82ff0ffe023c1ea80a30d8610dcb2082fb10320394808408f86460e5c2fb83ab1169017601f805b00aa10ac191885b030a0c14183805d073a0a2c04785f5036e115406880bf07aa045c2fb812d114e5e541f740bf860e016c01f805d060a0e7402a808f0bea0614068845505160bfc051843705460eaca2f839681470e7442d82f30d6202c4193978a811f0614183830500ba0e74145803f00b60154191885b03be029c15c81170bee06d435880b108a25f9c193890b12461c5202ec03f00aa016c0c2803129ea0c1417f830700ba58f400a808f014e1ffc05140a785fe0c1c20440a386460f041748117045e208c88d97f92219023e191813880bb082402a8185060a0bfc183805d08ae11bc08b83172d065c4202ec307060a01542fa820b007e015402d818500620c1417f830701ca1b4c91f88d51192278c025805d021a469c09880b929f254cc08e857305c600b40cb97610ba1017602e80a92c3a4e2c098405d885662ac09886b12f0a0c041fd404b81020fe45a9403f8062023c3619389060a023c02a8031060e016c086803f07ea16fc105818508564774054974112061ffcab3403f80aa00c4a7a804b007e0c8c43685ef103219b4877403f811e059402a832305fe012c06f85cf060e172c182843700621b0c17d81850146017423791dd133a15cc94080a7007e0f9a053c59501a23c7c7f581030bda06043cf93b31ffe07e48bf40a380aa0c8c183831280bb0844053404b821a0c14047843700aa0c8c01886c3060e0bec0b2818505fe04cc09180a30b2a0c4c025805d014e115405f981305c502fe24a86510a2e039425880bf03d1029e1cc8231014d0176086808f0266048c051804b060e0154191803106260c1421b86c305f6059417f96f900ba08c40e3900c80bb0c1c04785e9021a04cc09180a3009601541918313030a034402e404b860e0154191808f00620c4c24a85af060a10dc36182fb02ca06141f398090ae600fc025845501a2043c039872d27a6018c0c58ff91fe63fd47fd81490e6200d421a875312924964214410f892a1654c0982e30ca21802051c30700e20254182808f086e015419180310d860bec0b2818505fe0c4c05183e7007e0344083c0e51e3d028e7aa85f501a20394792408f80b60154215832310b606140188305060e023c179839d07ea028c0da86b1051602c4b2882ad118e232c3c5948713060e5c1008107021e0bd440297e924860fba087c30705e60c141ce80b100aa016cb28820111a227ac358842b00620bfc180987324fe19647f34107a6c65b9409e408f811e0154191803129ea0c14183820b03e616fc03e83bf020e0bac2f48f3f060a16fc183824507cd041e182813100aa16fc03e81111e5e015402d8305026216fc1c688d113d600c4a7a91ff060e0c8c0f9842b2e620254180864507f5023e02d805508560c8c0c28031060a0bfc183808f302e424c0838f3b24c20254bbc903706d6551c9a8938481e702c4079410781e2041c17980f30739041e03e85bf08b203ceba0970d2ca1023e02a832300b600c418283070b2a1f6404a8071011e3cea051c2f302220fd2047d5d328ea51b41b58af31e6501c6040807f07e9015605b8071030a00c4182830707be123c244807d00aa0344145845d2e7a1b4c9b78ab711522d4c46c87b901e615fc48780a9058e0ccc2b64071830a00c4a7a830505fe0c1c03881bd0d8610dc9e480b92c820bec8ee938b07be0b8c22e92430c12548c239810f0bde1f4c0168a2e80e3016c0c28305016e0ca424780b12ca2231c8c8936f09de00c40c294f5320e0bfc22d96d5060e0f7c36f9449019a28ccb7d96cb2e021d743df8a0b0ada48ac11785ef1f85016e01894f501460c1401894f50826109c18383710416061417f805b064601c4ba08907231223fc8c88029011e163cc3f866f247e0aecac597a10389023e1838371060a104c105832305fe09dc3404071815202c48ee858e80b7104c1b88185088a01f402d81650576034405b84750416109cbc980f32d565d0202dc4450b1e02c408c4031811e02dc0184055843e0812018c107011e00c4038805b060a0bfc18380550d5203240898313027202f2089c18508120ba4089813988e228d2089c965073a10541a389b880ab023c0188071060e00a42c7827700aa5bec15b410780620c14083408f8062116c182805b00e21aa406483070db2628c0f58f37011e044c98e86f70d66054409c819d041205d4573809b02e63ec440c92d5071200646ac987882e71fcc10c8433071205ccc5d831882eb0ff403f82b72a5e05d20cec30500b601c406486a9022606741fe8fa6833b0c1c182805b00e2032401886a90226628cb218ae701363e749ee80192a3a542c9808d590866596a09cc6a91e29044ec838030811f590c17f8307011e1664267408fb146) (q (ReplayFast.packedGroup 6 0x1de05b848d093e220c0dd40278062065c05b817300ee009c0c0837c804f02dc018819702e601dc11480cb024e0bcc1948243036218ac9f082f30652009c09882f9048600a4230858f037e0b540ce80cb10be0cb43d78029152e26dcb9095d1056106c6849832905e6218c16a879b01aa24ec4a08909115e03e4126965d05b1049e0d980b31f9206c406496eb05820b0c15e82f90df24e7203bc0cb093e1234178834d0316153403b820b0a96049c8494173816e05cc0da8585037700a424f834d0b22062c2a681010a9506d62c28883093d06c605e816785f2059a0cbc03101960adc05b83af07d642d405e82f902ce0adc05b83af07d611a436f939d2e024d447d080f11e7d05ce2c2848c819700c40cb81730b3202dc2ca8097008a0adc1d780cb11160be43ec822d0d2e218caae82b50d12294454e84fb0576104411887932131065e0b98599016e165404b8045056e0ebcc8381c701ca0fac7fb41758fbe11b42128474819715fc1be849f016e011415b807d019619c407c88a923221884c8384ea819702dc44582f9080a08d406584a8812f05cc2ca8599016e039c0ba8097074606c40da8197038a11b422781ba838b16642ca817302ea06d40cb81b112764644b9381bb90c613ea0cbc34d05e206c42bf81970dd2023a0dac5990b2a05cc0ba8097036202dc2bf81b305e60ca40da82d50f3624ec8c89907018d06d62cc8173016e16540ba8097036215fc0d9802705f204c20d9c0b7004e0e8c07380b32c36233446488af127a03dc23681b3032e19620d9c44f10c60be420841b1816e15fc1be849f03030d7c0d280b305f2065a04bc5990b2a025c0c0849f01660d7a0c0c5990b2a025c374808f0b3216540b980970d0e02dc07380b306520ee4c838503018e113cb49409782ea166405b81730b2a06040d2809705e2009c1ce41a5880a009c24f40978b3202dc2ca817302ea060404b83b9017906062cc80b702e616542bf818105f2065c1af834d06520b540ced04112861e6a0cbc0b7032e127c23c86710d5e07320cbc0b7032e22bc07b80cf273a071a0cbc8cd12820cc4246879b05ad062e047849e830302dc073857f05e20f7c1be82f32c361abc46381cd2322033c9ce807a82eb166405b81730b2a0adc1d78175017a0be40c08fa124c65bac15e927f0cfa19647fb41818cf60adc343807d1e7e4d4406a8ff682eb05cc2cc80b707d505ce2cc859504921de4181803102e603240dd817510be00a4114836703020adc7d580bd0faa1f6413f82691f5e3eb478a8f9f0e921c7c03a80a7814e08da0c0c5990b2a0c0c018817302ea217c014822907ae02f20bac031060616642ca822905fa06040d941738b3216541818031045202dc0b981750302061644182268303191c0e98625127a250448088af030212e43194181906616420bac10310be06e401441738afe101424f8479016a148c341802905fa05b608181b9036505460f28559075211e200dc7bf003504e6bf28232826716641f58325216904b61ff8f408247314c6658d731aca35b4218825c80af60b402b411d800259bc421884121d504661af84ed0a5d045e0ab82e2821f438420190c481bf037c0874113918a1efc50a410f9e823d241bc8f42820702dc02240f38386011c1ca40df81be43241bd90d481bf0ed420190c2817f1bfc25b40a791d626f421f40a38b0a10e2002c005094d023e02e807788d6220c03b8591005202dcc719243020212341a682b509da152a03bc88308d6527c36b8a371c26113403b806f06ae32e406a808f056e0f240d7846d1d46250400988af00fe0fe407c408fa89203343ae8469037e58e4a4c95831d4620bc4b482b509da1fb420d843b1c8501dea4f846b110634bc03b82b703620d5c51b8e132e4e464449d89c50606360a03bc883146e384c36b846b079208f47339243142a0ad43dc8a5107e2288202ec40b00ba24ec49e919113a6232403b88831ba628dc6ca844d011e59ec671408f881628dc6ca81790dae033409285070f7204c46d1976301aa4f8c6e686730cde004c1fc857880ef0adc205805d1276464436b88831ba61adc27b8a371b2a1e1c671963904f10176205846b1106374c35b832d146e3654226805d08da10744a58a17068606c46718daf047a0ada02ec8831ba60ec41de8daf0c4e368a02dcf7f22e60eb48b640559e7e42dc0c0907080a33cec0778ff2806300c4a81803f860a0c1c0c28055064600fc02e808f00a207f4145828d051e016c0ef80a706d25c6c20a816d045e248c493891711f601da02dc18500a20a2c047805d00aa0c8c02d8031060a0bfc18380df082203441158ff280a30c1c17f83050062016c02a8323011e00fc02880a701be0f5402e80e5038e2912028c08f00ba00fc02d8055064600c4a7a830505fe0c1c02880bf0146037ec0b93d72a16088ca3a85952e9e02040e38f2a81470c1c182803129ea061402d8055007e0174051808f05fe0c8c06f9683047e019c120987326ca062452185950fb20204c4b8f5881bf03cc3ff80de81e7270420a40df8856037c079856e81bf114454940bf830a028c215885b0d8659049c491dd021a02a405f83c114920ceca748414817f0c8c2f740a38646177436184372c820bec40c85ef1e01014604782ff060e059417480a3036a014476b40a3811e016c02a842b10b6) (ReplayFast.packedGroup 6 0x2ae2de86d3018216fa050c85b01a612142d781b7018a031c1a786b1235e02dc0b185bd091e1b4c05780ab08aa4dbc5a988d5009a23244f180a1234e254c1c384930e522192062d575022d02e606980cb00ca15fc01481012486104c2d182c50da6115406084450172060406340c180fe2d4a04ec1710be619acb04907680df55440ff404faa0601ba00dc0310036002c17e801c80374e74027800b0dbe005435f801d2df605ac230887b019a04844db88270f7e006c36580c10282127404e80e3281a073c065866b03950306005830302d9013e067801500165954092802704525bec027801d089a05d449d8909019a1ee494b83030c8d023606384ff037501c63308196802b01c406080c510be005401880db022e002c44180b7011a156206dc0c510be030406d866701e10196060866300ca031442f80f1816e11da032c0c100c9037600583e281b727ec329839a818b037401480c501b6083c3e794f1007e002a06ec02900ee0374a7a959f0015037606280db806212a2062c029018211ac00582b502ae06e405b85f90889030606080b70062490c062863f008a220c34c40c590be17bc40c864d02f242fc92183e480e30314ac880c5016e00c40058125103217bc11480710cce013c4fd83212285031610d80b70052217c2f7807100620f9440c8151036a0074783885b0ab211e4186886301b60c0c06682810ce2191c3dc96c280e302dc0188045001600a444183dc809f067415b959f0016010200ec04f016e0072010c09500e23cfa00ec01d231a0594027802104520fac18492e7320e51243e384b5052900860b28020809f00742cb80c4803b059400e80dd009e1ae408540dd82a6007600e80b70426007206dc41f085612a200ec06f02ca007415b83af01b60f8406e807d1e7e1cb49ce40dd81b6059410d837c81b70adc0b283af003a036c06e8f3f00fa049431e40dd8e5a56049d340db82ca0faa00ec01d2392462c09f86d90d724be40678145021a0adc0b280db31da18a40c688c3115e03e42bf80c481b701fc09983eb064a03c47d0401d81b611040ea82570d7e5f7c00e82ed00ee441417c80e281b7059415b83af239e0c24232807702d2036c06e85a10bde0fac13e416983ea07bc34481d716ba441209fc6b90db204fa0a9c165020504ae09580c6827b5bacbe1816e826f045c335412982524312052c0d913290276052809d0ac100d601a8492825b0034441872e82533d141bd90d0824f3d041d690c280bb01746dc41199e820f3c7a4410f87a64322082c53304d6076207bc29710f5025e0878f4481033d240968f4680f706cc03d90c906b2435203dc3cf074a430a013c2810b45002e08c8027030a002a013c07b0017002c1148119018e044403b802707f20204181829d024e062a03dc00b00ee1f1c107400b822208a406381190846041403d893d08da5bec005407b818e046405b8229020a01ec08880810afe025c1fc88c92f0a03dc1fd88830b8e0afa07bc8c9016e046406385772ca21a8c08081fa812f123c4ec80d50c4a0e8449e87b9041e08ea040c0c7023202dc1148081091e276405880d511621892040c229018e0464211808108da11342de81d30a9a04042934081818e046449d893d1282464446488af2e4e5e1404083fb1106040420940818232031c058857701ee5c142dc407b820a0444b7d81110452031c08c8423001603940e3846d1d923fdc49d83d7005a464478f807b0102025c7fe910505820af41598381300a0142082c119030a1f1c09a81010532083c55889b72aba585c2eb80970c2e1cd408286630385046609b87d50f9e1ee423181290ce2490c28786cf016e11e40738111018e0464b1b8101093e04f443d944929aa02a414d413d8202293405496fb053504de23181290ce20b34921850f0d9e02dc23c80e7022208a406380cd246a56cc27580e508aa04647fb969707ae0e1424f837d06124b7c3d896e5009504a605b811105fa557443186890d260be40e281a4822302dc09480c72486218c15a811109d213ac09b8478822304f410f8111110613b41068227020205fa09ec88302d104de31d814902a62222094c229018e02dc09b8129027a111423a92e72b220514162863b2e36063a09ec10106d604f4a2492e7072640ea094c137016e031c09484e908f212a408881b0825304dc05b80c702d206ec06380b7026e05a4005811103620aec9218129058906c6080813d038e5f320b4c2b7088a1224360810114ce14fc2a685be826f04dc06380b7110613a42758479050a0e3209bc85f033a031c05b888308f20e3446584bb2486143c1a982248257044410f40c7806202dc073835f0256140c2278229018e11b2095c6df006207942b780b7025604c41af8a150c92006c3da8a9700ee05a43a183030361031e49d9191018d04ae09580b7065104ae09582d503ca15bc921851300620d7c06a81370a0603341148a52826f10841148136825700c41af88630256140a0f2c367005200c431541dd836e16b20e6d12906f244d20e2c4eb01a610141af80b1016e08d44e38ff324da3e720a8c1e502a213a20ddc21f065106d640c836b027a17bc82e41b3a1a243141bc90e0833b0674018863e833b11140cbd503056d06060588a7482e714f4ab941698b0a0d3203bc0cb0b35009e065802700ee02cc2c281691f4d)))) (q (q (ReplayFast.packedGroup 6 0x2a056d1c9001502ae95d800a814f4a7400540a3a542002a050c6d500150276375800a8127193c005408d8cba002a041c65b001501f632b800a80eb195400540698d66002a033c6610015019636b800a80ab165c00540518dea002a022c6f300150106377800a807f1bb4005402f8d72002a014c6b50015009e37b800a804b51fc0054021a0b6041408a401d946e002a00dc0930015005628d81ca801700fc013801d04fe08a400e80270016006c00a87391fee0bf40e34015803a0924013800b008208a400a85af01961de485a90b900420ad431d90b709fa142485990b10e961c8c21f91d301450086114801d0ef2005432890b910a242da00ec027002a009435f800b003602dc020822907d60084014802f0b4a19442f0862d2e7e423c7fb801d046100be00d80150452002c02080250d7e009c05b83eb004200a4275926103da41c42f981b902f900a6930802901420ad2014c5a50ca21784b9f8630804f002c00d80b7008208a400a802707d6008479f80cb00fa42d41ef837d073203bc20f844f13ea0cfc49d8651232256a402a4027804e006c17e80e4804f00a400580b7008208a403a807f01961de416d82fd06060194013802f008a03bc85a90e504d22042022c2491fee3ff480283e504d209cc028874906ce3fd439280a6805f002c05b801b00ca009c11487b9005e3fdc1f2864724860e8415a817b09d500be00d81c68053006c78f82fd00ca009c0688082804b006c00580b70082044401482610baa023200ec2f9038d006e00580b7008208a400d83e5005e4b9c6ac801d018e09bc0dd401d804a006c005802f25ce5a2c9ce800b016e006c1f2801d008a218c07140458ef2032ca06806900ce0a1c37081ce805f009400580b700360f940208229002a4e74973802f018e06ec0b0826e805f1b742d295a1029d0096005804100fe006c05b83e50452005479f802f0049002e05b80ab060602b404e84eb008a11e405580c704521014058800b00520f5c7d082fd24fa0844166400b818e02c4114885b0d621ffcb2882e1119a232c005890512321564a80830d08a60a84450409d808a006c056802910be216c2ac80ab01ce031c431802708a20c0c04e40ad808a002c10d40ab815a02bc0558045045203740b340ad815601141be80ad04520f8c23c8559061a00a43ff885f01ce0be4013863508a202e448a8339021a06a4b8840b9845246444908377104251241e240ad808a002a055c04501ba011405580ad015f006c10d40ad8452039c00a80bd2ba6423c1cf8230815708a400a8235034a574c84740a183da0524838409d80521ac423c8559059a0b7c2024041813a170400d80410339027615b8015000628640ce408f832a04e203bc6db295d019600a885f020200a2026d131228e450c2c5905c8097457c8b5837922ed0096992829120764c6c095400380060bfc0018a3700960094014857f009a034c17c8103080a46bc063404d800628dc0128029089e109405b85db13d1012e0018a37004a00a417f863f000628dc0ef802501961a5c04e4025800628dc03b80cb146e019417f800b2caa04d409b81010d76585caae89b70c2e209c34881410f92175c24e85df0832070a001c0250006165c05d82b7004a077c00180e50196034c0258563023e0b8a025c0cb0da6000c01295130afe490c02580c10099014e06c980c809b01fc6f780d9076e0cac1a0404b81a601fc369844f2c4d009601881df0006039406580250ac6055415a40258006490c2cb857f0da6034c012844f2e4e464449d804b009a29d40298c9507621b9404740538162023a026cdf307625cd4047404b804a220c00186d701a615fc291961510522094b9388d9112e1b4cbdc87b910fa101c02688d511925ccc45780cb190620cc02581310606317a026c6b70b99009600192430062165c02680251bf631e46f78e0308a60c6c0e48de0804b034c36980310006165c2bf8455004a3a0ca4f837514e900969b788d9112e23544b580d30da600c400186d70b2e032c2bf8523065e1d542ba87b9105221f420380530d6e0092029c523194e076c35780f506f614ea026c0d30006490c0188597019615fc42f805318f2327c13d804d0261014e42f8003248600c42cb84310d62014c6fd825d1bdd014e3698003248600c42cb80cb08aa05ccb4b8db9009b1b4c0ef83030096048a012c32d01fd000e05b802508d6113c00180e7045227a2001c02508d602dc065806503be011400180d113b2169c01383bb083e0d6c169400383be009423580b7008a000c065857f00ee03948c68ff901564a543ec855100a5009605b80cb0afe009401882cd008a02bc27440258062031c05b81df0afe002c166802901a246bc20280a101ca1a7c7fb40038196000c1828025059a1b4c025830306f900960ef8003004a0c140658065090a031400580b70142031c01484310a6e013423640a1860617c2026c0cb00ca121401280c500060c1400581df0a6e5ce2012c00303be032c01280c7060a02dc00580290a6e054442f8641016e01fc095808d2356051c2ac40258006463403b4003819601942bf80770a5a034c05c885f014202ac013857f01b61b4c2338455051610bc42d80b716a6079c0ee8ab714ea1224026802511aa0c4418787bd0f7602b448080030a2a0aa427340db819615fc057c6d30181) (q (ReplayFast.packedGroup 6 0x740728845205245ac075874113763f52007c0d519e9003600080268017028403e80c10016026c00681bd005e020c0a1806f01de010c460804c801b002c04d8025003e01f403c8b3f243200b4251801d01d204fc08d984102660044a19800f10ea1f74006800302fe1f843fe802a805b01f40ad402b9e363f7c1a58fe280236104a1992210b02003e98187d5006d002e03e80a101ba003c008982d0016026c03e8045096e070a008c00b00fa026c022800b00fa026c01584ab0bd605e40958195033600b4424804a80171f6c005400f80fa050409780690b4a177c04d80a1001e0b740c18418801f01f404d80a1002203740074011828201dc54f8014801f01f40a0812f00d216942ef81890136028425b921300ae0944007806d00aa4a442aa86128013039488240058196009a000c00100ce023403e80090176001490a9411002201ac384800f008e027401f805528e5002602f800100ce0234057801f00f202044e7806700121f54ad9405f80ce000406f87db011604a2000c07d022e019c04681a7034600c4000809d007e015402f807b00061e04073887d142a05fc20784070fb221c47ab96f300c205540d590cc80f71f54000c08f0172069c03e8067011a02bc02f811100f6021c41e88490002566486d83592199023e03e8031056a019c088826321a101ae033807d000a504403540838132045a040c09f075a0d2486a406b812e029c08c40479de23b8c1bc84031dd2188c75940438086011c056405b84c601fc7a1405780ae016c78880d71e15016e1a584031e11015e75d8eb907fe3ada014c26d23b2085a011c02300ca118c014860f26720f4443f40298046490c011846300ca023c9ab8083283e19a40cf819902ba02e40148741102a0c7c8e2836e805302e41b092af0432016c86d83b51e9d008e0478083004601f408580290946174c4e6402380ae040c0114057811e020c01484a3094205dc38186ff1625008e041808f0046015c381873d24ca157c251806506aa05da02bc0af0941008e047808300ae010ca1984f50a92129c38192650126020404184a726ae507c0df8417081a57640b8802306ba01ac0cf8f5304323bda049c083094e507c03e8607082e103497095d900460d8c03583e70aa6030c77b408f906e62dc0e7408380d2020c3ed80b6810702340418095011e024c08880de816702bc15b40a7812e0d24087409f9e920e947a1408f80620234041809501260ad404782b700fe0dcc19a408f80aa023a048c06501ed023e049808d0106006a045c12706b20f4c7a140899b06220c6b64087a1620d648594085892e029a040c0652609002602a803f013a01f404684a109461c0c3808007001225ca031c02f00525baa002c07d011a02ec90a86ff0009004690a84b3002260ea02fc509167d015e034802928650136050806924450116040804508060d2c8634045810243ac06b90c8807700dc0558372806f01e42508b3f09461bfcb0081e0806b054409c402d805a45041b2912c805b12ac1bc804c8057028403e80c1005a00ac045808700fa129425180bf013d00b6016802b011600d4a3b807d006e066c0424037814201f401b808b01ba015a01bc08b00fa02842d28125032a16a201ac02d0056022c03e81c2805b0a0c015c07d005a00ac013402d80fa028402f8063296e1a2c022402b818e023c016807d02f202440448039018a06b401a802b20a6414482b93cd07fe4162015c5eb00561da407a861b006e44ac41f9132806f162c85b402b806e186c893802b226d00de85c93cd024500d603e802d012200e40d680350c364f3408e4035805a00e4062803b018e023c03e90c3006a4444826802b8b6e000c0154035807240fc03e80c7011e00dc01c924301c209c48618731015a428c8698fa5049616dc9fd8c5911ce02cc4a8803481c300b4044807d01e5024604884f90a22038486a81790bd601f401680c7032a214c07ad127226e44e42c5905281c3024403e80e0811f028403e8069015616943a785e1024a023c04840c7814201f406380ab0e9e4f7a063c0c702a600b485940c78616054c86a8857061601f40a9803d22d2031c8338195296e03d4282919902ad031e050807d02a60c2c8b4803d005a04341bf80c70dfa055e426916a82a700f403195f282a3054c19b815082a7054c1c182e522a1054e0a9915a809b44ac1d991268097013442a804a82ab340c0bf8d171a1e3d8c622415386ca459a0a8c13907660ffc8a6414f843a1ddc14341478e7647c20a0c5a5024904fe81788470efd015e25b947700ad04e609c9159229e0e948ae4139827245941bc916e82730d641e79168813f01dc2d28195013d002ea62800a826f54a4005406f80de002a027c04f001504d68f7800a82674eac005407180e2002a070c0e1001504c6103800a825706840054085810a002a089c1130015027e04f800a824b4e8400540c38186002a091c2cf0015047e173800a8133026400541118ae2002a085d4df0015040e21e800a820318bc00540ff86da002a07ac61f001503c60af800a8137026c00540ef8802002a073ca3b0015038e2b1800a81bb510c00540db95ce002a069c34300150346164800a818f0d4400540138026002a062c18700150306b16800a817b4ac400540bbabce002a05cd54d001502de996800a8163527c00540afaa06) (ReplayFast.packedGroup 5 0x7400380650eea044c00980010166052c0a489db02fe33bc22681af110630fca788d12800f0194009801d019600043ee800500ea047c0048019000e039400681e90a124df42ae8105056e00440a28149062a33d418e984b01aa034c40c802c8023000400c80cb000a003400487dd003a001c07281e90a12157415b937d00e601d408f862900621efc0328013002205c40f6928906ce044c05e801703824984084871d104214ac124830304ea1a6c9c2802f004100467cd908501da3fb2006c00500e2001c00c80cb000a01d408f862900621f743dc8065002600740068113017a208404280110056052436883c90e5e48e40f1859f11b2603c73e402b879200c466f83030796332a008c29d07921cbc1e18011001633fc09a8d1e802348e40bd8966801b0074072811f006200040b883c90e5e276c4298ff0800f4b9c057800d0606001403a803100020adcaa180072d160a4c008899906490046065800500ea002400c800d009e01940098001249a000415b804f003a00944b48fa1216a40ec85d89990a6a0452006d449003a091c06587dd000a01d40278019001200c43df87b900ca004c0008309273a033cbe58071015e02e401282f7088e044c00682cb00225d7c014c3c906e900460088fa080433e440c88105117a01744c5814d005208541918021022a0a947c7402991be239c475895125e209b488a4019803200a4065802a805b4074422901e8033032c01580cb057a0c0c0588009000a01d4018806500260074000801900e2014405780630276498c09e867d1e621614044401981960acc16082bd0162001403a87dd0f861efc0328013037e512423492df01221fb440c81f701fa4f14b2796ea8013001403a80cb00621f743e187bf003a01940008009003206fc0279449024200b418182b3009100b618480c904fe07440e787eb260900660048019016253c401440198012032c00c8303005600a605780c880330074072803100020fa418480bd071604b476440098196001403a811f00621f743dc806500260074000800907d60fa41848323026a044c05e838f07220a7408082212dfe208415b828925ce0394096802d0a124e147fc8019005100b6072812d049e0224016859d15ee236c5108d50805b352c6658455125500ae01780b6803f01940514009819609fc002801d003e02f41c892e70011007e13f8075003d00960008784803f007406580010f0a002200ad68b2a850046064810500ba0dd41d0829e801b08742c3814e8017345c66f896519e1000604d8001001a1f6c00580e3038600340088055026e2cfa008c00d320e002c08f8015001a0f341318f7122d2))) (q (q (ReplayFast.packedGroup 4 0x1fc2bf80f9115e250400488ad097603641e4888303260434aa580330fbe03c468440098062032c0008055056e01fc0088009025a02c406480030fc23c52004c0110002015415b80cb001a16ac00492e91f4100260088055025a02c400440118026000402a80cb002202541818008802703940008055056e032c03f8f810b563c7a008c0cb0002015415b807f020d002600187e0800f094401d81e0800b032c06d80070f9e039c0328a15000a0c0c0658711001100361e4872e800b0034003804f000a00c400887a70f56296a008c06528924b9c00080cd0f7e044c1018014800b001c032801301960004002807500220334a2484690a0e04843e58147002e044c39e873f039e00641b0839125c90066234804f000200e492692e4802f005c0038011289203343df800500ea032c004d6a10011005e0328011000a01d423481bf087603dc1499542802302bc0068303000e00443e780e68023001c00f95bd00ca572c0028075105e1f3c50a400d803a0394018800700ca032c00080b906121eac08981f107d204b47fb4009815e02e43db4007800e01943ba811300120334a2487bf04060092004c065000e1dd408987790002002401881f08013019400387750226000400681710ef2002401883e920e1003606580da8013032c06d8031023e) (ReplayFast.packedGroup 3 0x2734251925504cd001e0029449009e12d40038611015600dc01a4007800a0fe425a8065056e001c08f805b0046495413180590b5600f48b3830307223f4c01481cc8013000c05c4007800601040608069000e00dc9b680348007641c00e80310196000402a82b701b2000c006872f00fe0024017857f01f222a445689d30976004c685805302960edc08f819301a2043468f87070015003600180cb0002015415b807f001215fc008800f01aa00340528015025a02c407f8cd9089258aa00ac02f128224fc45784bb01f6064c05480b5021a4ea466c401380ca032c9218a15023e1ee4157401180aa000c0658001056e)) (q (ReplayFast.packedGroup 2 0x740724007800a000400180070016003438280cc801b000c0008005056e01fc003800b003a009c072812d256e0fe407393611e4d002e00592e7000a0adc03f801d004e506c072812d07f2409c793826302620ad2005c1cf003a00140ac83f92c2204b4816902306f2409a003c005000e009c00d80ab2486) (ReplayFast.packedGroup 1 0x31001202bc003930f000a000415b807f000e0074001800b025a0fe49c98f268017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42541 : (runProg 6 (evenMask 217) (s42541,get4 s42541 0) p42541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h64 h72 h80 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42541 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 Z2961 60),(R (R Z7076 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4070,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1479 29),Z4982,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2215,Z5537,Z2215,Z2215⟩⟩,⟨⟨(R u8 Z160 8),(R u64 (R u60 Z3276 60) 64),Z7325,(R u8 Z160 8)⟩,⟨(R u88 Z1033 88),Z4207,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2308 45),Z5720,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3528,(R (R Z7486 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u88 Z1238 88),Z4404,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1855,Z5237,Z1855,Z1855⟩,⟨(R u113 Z2507 113),Z6389,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z574,Z3708,Z574,Z574⟩,⟨Z1388,Z4654,Z1388,Z1388⟩,⟨(R u39 Z2031 39),Z5385,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2713 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2999,Z7128,(R u65 Z34 65)⟩,⟨Z927,Z4104,Z927,Z927⟩,⟨(R u29 Z1502 29),Z5016,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2238,Z5588,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z227 65),Z3352,(R (R Z7412 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1102,Z4258,Z1102,Z1102⟩,⟨Z1759,Z5141,Z1759,Z1759⟩,⟨(R u45 Z2331 45),Z5797,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z491,Z3572,Z7592,Z491⟩,⟨Z1304,Z4462,Z1304,Z1304⟩,⟨Z1871,Z5268,Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z6734,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z605,Z3739,Z605,Z605⟩,⟨Z1412,Z4910,Z1412,Z1412⟩,⟨(R u45 Z2089 45),Z5433,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2764 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z3061 60),(R (R Z7194 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z984,Z4142,Z984,Z984⟩,⟨(R u93 Z1534 93),Z5062,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2255,Z5620,Z2255,Z2255⟩⟩,⟨⟨Z293,Z3434,(R (R Z7442 u16 16) u80 80),Z293⟩,⟨(R u88 Z1135 88),Z4316,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1820,Z5181,Z1820,Z1820⟩,⟨(R u109 Z2363 109),(R (R Z6041 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z510,Z3617,Z7712,Z510⟩,⟨Z1337,Z4526,Z1337,Z1337⟩,⟨Z1949,Z5321,Z1949,Z1949⟩,⟨(R u113 Z2556 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3799,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1428 60),Z4931,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2159,Z5462,Z2159,Z2159⟩,⟨(R u120 Z2817 120),Z6966,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3169 64),Z7249,(R u65 Z117 65)⟩,⟨(R Z1011 u24 24),Z4168,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u93 Z1591 93),Z5088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2286,Z5673,Z2286,Z2286⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3489,(R (R Z7462 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1177 88),Z4352,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1836,Z5212,Z1836,Z1836⟩,⟨Z2435,(R (R Z6309 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z548,Z3654,Z7754,Z548⟩,⟨Z1357,Z4567,Z1357,Z1357⟩,⟨Z1975,Z5347,Z1975,Z1975⟩,⟨(R u113 Z2614 113),Z6815,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z745 u16 16),Z3873,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1460,Z4959,Z1460,Z1460⟩,⟨Z2184,Z5510,Z2184,Z2184⟩,⟨(R u49 Z2902 49),Z7022,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2979,(R (R Z7080 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z883,Z4078,Z883,Z883⟩,⟨(R u93 Z1485 93),Z4992,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,Z5546,Z2220,Z2220⟩⟩,⟨⟨Z182,Z3318,Z7363,Z182⟩,⟨Z1042,Z4215,Z1042,Z1042⟩,⟨Z1729,Z5118,Z1729,Z1729⟩,⟨(R u109 Z2313 109),Z5736,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3536,Z7515,(R u65 Z447 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4426,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1859,Z5245,Z1859,Z1859⟩,⟨(R u113 Z2511 113),Z6542,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z585,Z3715,Z585,Z585⟩,⟨Z1392,Z4667,Z1392,Z1392⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5403,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R Z2731 u125 125),Z6894,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3042 127),Z7138,(R u1 Z38 1)⟩,⟨Z933,Z4123,Z933,Z933⟩,⟨(R u29 Z1506 29),Z5027,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2242,Z5599,Z2242,Z2242⟩⟩,⟨⟨Z247,Z3392,(R (R Z7417 u16 16) u80 80),Z247⟩,⟨(R Z1117 u24 24),Z4270,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1763,Z5148,Z1763,Z1763⟩,⟨(R u45 Z2335 45),Z5809,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z498,Z3578,Z7689,Z498⟩,⟨Z1315,Z4487,Z1315,Z1315⟩,⟨(R u109 Z1917 109),Z5278,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2528 49),Z6742,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3759,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,Z4915,Z1416,Z1416⟩,⟨(R u109 Z2116 109),Z5441,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2772 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3065 60) 64),(R (R Z7199 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z989,Z4148,Z989,Z989⟩,⟨Z1553,Z5067,Z1553,Z1553⟩,⟨(R u60 Z2261 60),Z5638,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3452,(R (R Z7447 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1148,Z4327,Z1148,Z1148⟩,⟨Z1824,Z5196,Z1824,Z1824⟩,⟨(R u45 Z2383 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z519,Z3632,Z7721,Z519⟩,⟨Z1344,Z4531,Z1344,Z1344⟩,⟨Z1957,Z5328,Z1957,Z1957⟩,⟨(R u49 Z2576 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z693 u16 16),Z3816,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1432 60),Z4939,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2164,Z5468,Z2164,Z2164⟩,⟨(R u127 Z2828 127),Z6984,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3202,Z7272,(R u65 Z127 65)⟩,⟨(R u88 Z1020 88),Z4182,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5092,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2292 u124 124),Z5687,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3496,(R (R Z7466 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u88 Z1181 88),Z4374,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1840,Z5217,Z1840,Z1840⟩,⟨(R Z2457 u16 16),(R (R Z6314 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z556,Z3671,Z7776,Z556⟩,⟨Z1362,Z4583,Z1362,Z1362⟩,⟨(R u39 Z1983 39),Z5358,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2628,Z6840,Z2628,Z2628⟩⟩,⟨⟨Z750,Z3877,Z750,Z750⟩,⟨(R Z1464 u124 124),Z4966,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2188,Z5515,Z2188,Z2188⟩,⟨(R u113 Z2928 113),Z7042,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2991,Z7092,(R u65 Z25 65)⟩,⟨Z904,Z4086,Z904,Z904⟩,⟨(R u93 Z1490 93),Z5002,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2225,Z5554,Z2225,Z2225⟩⟩,⟨⟨(R Z190 u72 72),Z3327,(R (R Z7402 u16 16) u80 80),(R Z190 u72 72)⟩,⟨(R u93 Z1070 93),Z4231,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5127,Z1736,Z1736⟩,⟨(R u109 Z2318 109),Z5754,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z471,Z3542,Z7532,Z471⟩,⟨(R u29 Z1261 29),Z4434,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1863,Z5253,Z1863,Z1863⟩,⟨(R u113 Z2515 113),Z6630,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3721,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1396,Z4687,Z1396,Z1396⟩,⟨(R u8 Z2048 8),Z5420,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2753,Z6907,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u60 Z3053 60) 64),Z7155,(R u1 Z43 1)⟩,⟨Z953,Z4130,Z953,Z953⟩,⟨(R u29 Z1510 29),Z5042,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2246,Z5606,Z2246,Z2246⟩⟩,⟨⟨(R u8 Z261 8),Z3397,(R (R Z7434 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u88 Z1122 88),Z4278,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1800,Z5155,Z1800,Z1800⟩,⟨(R u45 Z2339 45),Z5855,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z502,Z3593,Z7694,Z502⟩,⟨Z1322,Z4506,Z1322,Z1322⟩,⟨Z1936,Z5292,Z1936,Z1936⟩,⟨(R u49 Z2532 49),Z6756,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3763,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1420 60),Z4922,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2144,Z5447,Z2144,Z2144⟩,⟨(R u120 Z2776 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3069 60) 64),Z7238,(R u1 Z91 1)⟩,⟨Z997,Z4154,Z997,Z997⟩,⟨(R u29 Z1564 29),Z5074,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2270,Z5654,Z2270,Z2270⟩⟩,⟨⟨(R u8 Z308 8),Z3458,(R (R Z7453 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1166,Z4332,Z1166,Z1166⟩,⟨Z1828,Z5201,Z1828,Z1828⟩,⟨(R u45 Z2395 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z539,Z3639,Z7735,Z539⟩,⟨Z1348,Z4535,Z1348,Z1348⟩,⟨Z1963,Z5333,Z1963,Z1963⟩,⟨(R u49 Z2590 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z714,Z3841,Z714,Z714⟩,⟨Z1442,Z4943,Z1442,Z1442⟩,⟨Z2174,Z5476,Z2174,Z2174⟩,⟨(R u120 Z2872 120),Z6998,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3208 u125 125) u128 128),(R (R Z7296 u16 16) u80 80),Z139⟩,⟨Z1025,Z4192,Z1025,Z1025⟩,⟨(R u88 Z1643 88),Z5097,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2298 45),Z5700,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3505,(R (R Z7472 u16 16) u80 80),(R u8 Z366 8)⟩,⟨Z1190,Z4379,Z1190,Z1190⟩,⟨Z1847,Z5224,Z1847,Z1847⟩,⟨(R Z2483 u80 80),(R (R Z6326 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z561,Z3677,Z7800,Z561⟩,⟨Z1370,Z4599,Z1370,Z1370⟩,⟨(R u39 Z1996 39),Z5368,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2660 120),Z6849,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4051,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1470 29),Z4970,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2198,Z5522,Z2198,Z2198⟩,⟨(R Z2942 u125 125),Z7062,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z2995 u124 124),Z7120,(R u65 Z29 65)⟩,⟨Z920,Z4095,Z920,Z920⟩,⟨(R u93 Z1496 93),Z5007,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2234,Z5572,Z2234,Z2234⟩⟩,⟨⟨Z194,Z3337,(R (R Z7406 u16 16) u80 80),Z194⟩,⟨(R u93 Z1083 93),Z4246,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1752,Z5133,Z1752,Z1752⟩,⟨(R u109 Z2326 109),Z5772,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z478,Z3566,Z7582,Z478⟩,⟨(R u93 Z1286 93),Z4447,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1867,Z5261,Z1867,Z1867⟩,⟨(R u113 Z2519 113),Z6720,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z595,Z3733,Z595,Z595⟩,⟨Z1408,Z4904,Z1408,Z1408⟩,⟨(R u120 Z2073 120),Z5425,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2758 u56 56),(R (R Z6917 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u60 Z3057 60) 64),(R (R Z7189 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z962,Z4135,Z962,Z962⟩,⟨(R u93 Z1530 93),Z5058,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2251,Z5612,Z2251,Z2251⟩⟩,⟨⟨Z281,Z3424,(R (R Z7438 u16 16) u80 80),Z281⟩,⟨Z1131,Z4306,Z1131,Z1131⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R u109 Z2359 109),Z6002,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z506,Z3613,Z7699,Z506⟩,⟨Z1330,Z4516,Z1330,Z1330⟩,⟨Z1945,Z5301,Z1945,Z1945⟩,⟨(R u113 Z2552 113),Z6771,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3773,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1424,Z4926,Z1424,Z1424⟩,⟨Z2152,Z5455,Z2152,Z2152⟩,⟨Z2787,Z6954,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z3076 60),Z7242,(R u1 Z103 1)⟩,⟨Z1004,Z4163,Z1004,Z1004⟩,⟨(R u93 Z1581 93),Z5081,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2277,Z5663,Z2277,Z2277⟩⟩,⟨⟨(R u39 Z320 39),Z3464,(R (R Z7457 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R Z1171 u24 24),Z4346,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1832,Z5208,Z1832,Z1832⟩,⟨(R u109 Z2412 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z544,Z3649,Z7741,Z544⟩,⟨Z1353,Z4548,Z1353,Z1353⟩,⟨Z1971,Z5341,Z1971,Z1971⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z720 u80 80),Z3861,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1450,Z4954,Z1450,Z1450⟩,⟨Z2178,Z5494,Z2178,Z2178⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7010,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7303 u16 16) u80 80),(R u8 Z148 8)⟩,⟨Z1029,Z4199,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2304 45),Z5712,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3510,(R (R Z7479 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4395,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1851,Z5229,Z1851,Z1851⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6341 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z565,Z3683,Z7821,Z565⟩,⟨Z1383,Z4614,Z1383,Z1383⟩,⟨(R u39 Z2001 39),Z5377,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2673 120),Z6860,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4058,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),Z4977,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2211,Z5532,Z2211,Z2211⟩,⟨Z2953,(R (R Z7072 u16 16) u80 80),Z2953,Z2953⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z2962 60),(R (R Z7077 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4071,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1480 29),Z4986,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2217,Z5540,Z2217,Z2217⟩⟩,⟨⟨Z165,(R u64 (R u60 Z3277 60) 64),Z7343,Z165⟩,⟨(R u88 Z1034 88),Z4210,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5113,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2309 45),Z5723,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3530,Z7490,(R u65 Z440 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4414,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1856,Z5238,Z1856,Z1856⟩,⟨(R u113 Z2508 113),Z6501,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨Z1389,Z4655,Z1389,Z1389⟩,⟨(R u39 Z2032 39),Z5388,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2714 113),Z6887,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3009 60),Z7129,Z35⟩,⟨Z930,Z4114,Z930,Z930⟩,⟨(R u29 Z1503 29),Z5019,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2239,Z5593,Z2239,Z2239⟩⟩,⟨⟨(R u65 Z232 65),Z3357,(R (R Z7414 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1113,Z4260,Z1113,Z1113⟩,⟨Z1760,Z5142,Z1760,Z1760⟩,⟨(R u45 Z2332 45),Z5800,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z492,Z3574,Z7606,Z492⟩,⟨Z1307,Z4463,Z1307,Z1307⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5270,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2525 49),Z6735,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z606,Z3741,Z606,Z606⟩,⟨Z1413,Z4911,Z1413,Z1413⟩,⟨(R u45 Z2090 45),Z5434,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2768,(R (R Z6936 u16 16) u80 80),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z3062 60),(R (R Z7195 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z985,Z4143,Z985,Z985⟩,⟨(R u93 Z1535 93),Z5063,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2256 60),Z5623,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3436,(R (R Z7444 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u88 Z1137 88),Z4318,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1821,Z5185,Z1821,Z1821⟩,⟨(R u109 Z2364 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z511,Z3618,Z7715,Z511⟩,⟨Z1341,Z4527,Z1341,Z1341⟩,⟨Z1950,Z5322,Z1950,Z1950⟩,⟨(R u113 Z2557 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1429 60),Z4932,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2160,Z5464,Z2160,Z2160⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6968,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3172 64),Z7250,(R u65 Z118 65)⟩,⟨(R Z1014 u24 24),Z4170,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5089,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2289 u124 124),Z5674,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3491,(R (R Z7463 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1178 88),Z4362,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1837,Z5213,Z1837,Z1837⟩,⟨(R u64 Z2447 64),(R (R Z6310 u16 16) u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z550,Z3656,Z7760,Z550⟩,⟨Z1358,Z4571,Z1358,Z1358⟩,⟨Z1976,Z5350,Z1976,Z1976⟩,⟨(R u113 Z2615 113),Z6831,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z746 u16 16),Z3874,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1461 u124 124),Z4960,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2185,Z5511,Z2185,Z2185⟩,⟨Z2916,Z7024,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2982,Z7082,(R u65 Z22 65)⟩,⟨Z894,Z4079,Z894,Z894⟩,⟨(R u93 Z1486 93),Z4993,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2222,Z5549,Z2222,Z2222⟩⟩,⟨⟨Z187,Z3319,Z7379,Z187⟩,⟨(R u29 Z1044 29),Z4218,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,Z5121,Z1733,Z1733⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z455,Z3538,Z7516,Z455⟩,⟨Z1254,Z4427,Z1254,Z1254⟩,⟨Z1860,Z5247,Z1860,Z1860⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3716,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1393,Z4675,Z1393,Z1393⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5406,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2734,Z6898,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3043 127),Z7145,(R u1 Z39 1)⟩,⟨Z934,Z4124,Z934,Z934⟩,⟨(R u29 Z1507 29),Z5036,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2243,Z5601,Z2243,Z2243⟩⟩,⟨⟨(R u8 Z249 8),Z3393,(R (R Z7418 u16 16) u80 80),(R u8 Z249 8)⟩,⟨(R Z1118 u24 24),Z4272,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1765,Z5150,Z1765,Z1765⟩,⟨(R u45 Z2336 45),Z5838,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z499,Z3579,Z7690,Z499⟩,⟨Z1316,Z4491,Z1316,Z1316⟩,⟨(R Z1920 u103 103),Z5279,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2529 49),Z6743,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3760,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1417 60),Z4916,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2122 109),Z5443,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2773 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z3066 60),(R (R Z7200 u16 16) u80 80),Z88⟩,⟨Z991,Z4150,Z991,Z991⟩,⟨(R u29 Z1554 29),Z5068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u60 Z2262 60),Z5641,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z298,Z3454,(R (R Z7448 u16 16) u80 80),Z298⟩,⟨Z1160,Z4328,Z1160,Z1160⟩,⟨Z1825,Z5197,Z1825,Z1825⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6111 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z522,Z3633,Z7730,Z522⟩,⟨Z1345,Z4532,Z1345,Z1345⟩,⟨Z1960,Z5329,Z1960,Z1960⟩,⟨(R u49 Z2578 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z694 u16 16),Z3817,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1433 60),Z4940,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2165,Z5471,Z2165,Z2165⟩,⟨(R u120 Z2867 120),Z6987,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3205 u125 125) u128 128),Z7273,(R u65 Z128 65)⟩,⟨(R u88 Z1021 88),Z4183,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨(R Z2293 u124 124),Z5688,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3498,(R (R Z7468 u16 16) u80 80),(R u8 Z354 8)⟩,⟨(R u88 Z1184 88),Z4375,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1843,Z5220,Z1843,Z1843⟩,⟨Z2466,(R (R Z6315 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z557,Z3672,Z7779,Z557⟩,⟨Z1365,Z4594,Z1365,Z1365⟩,⟨(R u39 Z1984 39),Z5363,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u60 Z2637 60),Z6841,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z767,Z3879,Z767,Z767⟩,⟨(R Z1465 u124 124),Z4967,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2189,Z5516,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2992,Z7096,(R u65 Z26 65)⟩,⟨Z906,Z4087,Z906,Z906⟩,⟨(R u93 Z1491 93),Z5003,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2229,Z5557,Z2229,Z2229⟩⟩,⟨⟨Z191,Z3328,(R (R Z7403 u16 16) u80 80),Z191⟩,⟨(R u93 Z1076 93),Z4234,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,Z5128,Z1737,Z1737⟩,⟨(R u109 Z2319 109),Z5756,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z472,Z3543,Z7554,Z472⟩,⟨(R u29 Z1266 29),Z4442,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1864,Z5256,Z1864,Z1864⟩,⟨(R u113 Z2516 113),Z6714,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3722,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1402,Z4702,Z1402,Z1402⟩,⟨Z2067,Z5421,Z2067,Z2067⟩,⟨Z2754,Z6908,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z3054 60),Z7160,(R u1 Z44 1)⟩,⟨Z954,Z4131,Z954,Z954⟩,⟨(R u93 Z1527 93),Z5045,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2248 60),Z5608,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z262 8),Z3399,(R (R Z7435 u16 16) u80 80),(R u8 Z262 8)⟩,⟨(R u88 Z1124 88),Z4280,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1812 u103 103),Z5158,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2356 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z503,Z3594,Z7695,Z503⟩,⟨Z1327,Z4507,Z1327,Z1327⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨(R u113 Z2549 113),Z6759,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3764,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1421,Z4923,Z1421,Z1421⟩,⟨Z2145,Z5449,Z2145,Z2145⟩,⟨Z2779,(R (R Z6944 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3070 60) 64),Z7239,(R u1 Z92 1)⟩,⟨Z998,Z4155,Z998,Z998⟩,⟨(R u29 Z1565 29),Z5077,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2272,Z5657,Z2272,Z2272⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3460,(R (R Z7454 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1167,Z4334,Z1167,Z1167⟩,⟨Z1829,Z5202,Z1829,Z1829⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6234 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z541,Z3641,Z7736,Z541⟩,⟨Z1349,Z4536,Z1349,Z1349⟩,⟨Z1966,Z5334,Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6793,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z715,Z3854,Z715,Z715⟩,⟨Z1444,Z4947,Z1444,Z1444⟩,⟨Z2175,Z5479,Z2175,Z2175⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7001,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨Z141,(R Z3209 u125 125),(R (R Z7298 u16 16) u80 80),Z141⟩,⟨(R u88 Z1026 88),Z4194,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5100,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2299 45),Z5708,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3506,(R (R Z7474 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1193,Z4380,Z1193,Z1193⟩,⟨Z1848,Z5225,Z1848,Z1848⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6330 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z562,Z3679,Z7805,Z562⟩,⟨Z1374,Z4602,Z1374,Z1374⟩,⟨(R u39 Z1998 39),Z5371,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2661 120),Z6850,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4052,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1471 29),Z4972,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2199,Z5523,Z2199,Z2199⟩,⟨Z2946,(R (R Z7068 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z2996 u124 124),Z7121,(R u65 Z30 65)⟩,⟨Z923,Z4099,Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),Z5010,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2235,Z5575,Z2235,Z2235⟩⟩,⟨⟨Z218,Z3339,(R (R Z7407 u16 16) u80 80),Z218⟩,⟨Z1091,Z4247,Z1091,Z1091⟩,⟨Z1753,Z5136,Z1753,Z1753⟩,⟨(R (R u109 Z2328 109) u125 125),Z5774,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z483,Z3568,Z7585,Z483⟩,⟨(R u93 Z1287 93),Z4450,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1868,Z5262,Z1868,Z1868⟩,⟨(R u113 Z2521 113),Z6728,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z599,Z3735,Z599,Z599⟩,⟨Z1409,Z4906,Z1409,Z1409⟩,⟨(R (R Z2078 u72 72) u103 103),Z5426,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2760 u56 56),Z6921,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 (R u60 Z3058 60) 64),(R (R Z7191 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z967,Z4136,Z967,Z967⟩,⟨(R u93 Z1531 93),Z5059,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2252 60),Z5615,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z282,Z3427,(R (R Z7439 u16 16) u80 80),Z282⟩,⟨(R u88 Z1132 88),Z4307,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1817 u103 103),Z5173,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2360 109),Z6006,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z507,Z3614,Z7702,Z507⟩,⟨Z1333,Z4518,Z1333,Z1333⟩,⟨Z1946,Z5305,Z1946,Z1946⟩,⟨(R u113 Z2553 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3774,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1425,Z4927,Z1425,Z1425⟩,⟨Z2156,Z5457,Z2156,Z2156⟩,⟨(R u39 Z2803 39),Z6960,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u45 (R u29 Z3115 29) 45),Z7243,(R u1 Z104 1)⟩,⟨Z1005,Z4164,Z1005,Z1005⟩,⟨(R u93 Z1582 93),Z5082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2279,Z5666,Z2279,Z2279⟩⟩,⟨⟨Z340,Z3465,(R (R Z7458 u16 16) u80 80),Z340⟩,⟨(R Z1172 u24 24),Z4347,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1833,Z5209,Z1833,Z1833⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6305 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z545,Z3651,Z7742,Z545⟩,⟨Z1354,Z4555,Z1354,Z1354⟩,⟨Z1972,Z5342,Z1972,Z1972⟩,⟨(R u113 Z2605 113),Z6803,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z721 u80 80),Z3863,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1451,Z4955,Z1451,Z1451⟩,⟨Z2181,Z5497,Z2181,Z2181⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7011,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7305 u16 16) u80 80),(R u8 Z152 8)⟩,⟨Z1030,Z4200,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5105,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2305 45),Z5715,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3512,(R (R Z7480 u16 16) u80 80),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u88 Z1232 88),Z4400,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1852,Z5230,Z1852,Z1852⟩,⟨(R u49 Z2491 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z567,Z3684,Z7830,Z567⟩,⟨Z1384,Z4615,Z1384,Z1384⟩,⟨(R u39 Z2002 39),Z5380,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2678 u124 124),Z6863,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4062,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),Z4979,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2212,Z5533,Z2212,Z2212⟩,⟨Z2956,(R (R Z7073 u16 16) u80 80),Z2956,Z2956⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2965,(R (R Z7078 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4074,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1483 29),Z4989,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2218,Z5542,Z2218,Z2218⟩⟩,⟨⟨Z176,(R u64 Z3280 64),Z7345,Z176⟩,⟨Z1035,Z4211,Z1035,Z1035⟩,⟨Z1712,Z5116,Z1712,Z1712⟩,⟨(R u45 Z2310 45),Z5732,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3531,Z7495,(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4415,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1857,Z5240,Z1857,Z1857⟩,⟨(R u113 Z2509 113),Z6503,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨Z1390,Z4656,Z1390,Z1390⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5398,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u113 Z2719 113),Z6890,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3037 127),Z7134,(R u1 Z36 1)⟩,⟨Z931,Z4115,Z931,Z931⟩,⟨(R u29 Z1504 29),Z5023,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2240,Z5596,Z2240,Z2240⟩⟩,⟨⟨(R u65 Z233 65),Z3359,(R (R Z7415 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1114,Z4262,Z1114,Z1114⟩,⟨Z1761,Z5143,Z1761,Z1761⟩,⟨(R u45 Z2333 45),Z5802,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z496,Z3575,Z7620,Z496⟩,⟨Z1309,Z4470,Z1309,Z1309⟩,⟨(R u109 Z1905 109),Z5272,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2526 49),Z6737,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z607,Z3756,Z607,Z607⟩,⟨Z1414,Z4912,Z1414,Z1414⟩,⟨(R u109 Z2110 109),Z5437,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2769,(R (R Z6937 u16 16) u80 80),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3063 60) 64),(R (R Z7196 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z986,Z4146,Z986,Z986⟩,⟨(R u93 Z1536 93),Z5064,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u60 Z2258 60),Z5632,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3439,(R (R Z7445 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1140,Z4322,Z1140,Z1140⟩,⟨Z1822,Z5193,Z1822,Z1822⟩,⟨(R u109 Z2365 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z512,Z3619,Z7716,Z512⟩,⟨Z1342,Z4528,Z1342,Z1342⟩,⟨Z1951,Z5325,Z1951,Z1951⟩,⟨(R u113 Z2558 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z671,Z3811,Z671,Z671⟩,⟨Z1430,Z4935,Z1430,Z1430⟩,⟨Z2161,Z5466,Z2161,Z2161⟩,⟨(R u120 Z2820 120),Z6969,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3183,Z7257,(R u65 Z125 65)⟩,⟨(R Z1015 u24 24),Z4171,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1593 93),Z5090,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2290,Z5675,Z2290,Z2290⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3493,(R (R Z7464 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1179 88),Z4363,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1838,Z5215,Z1838,Z1838⟩,⟨(R u64 Z2449 64),(R (R Z6311 u16 16) u80 80),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z551,Z3658,Z7769,Z551⟩,⟨Z1359,Z4572,Z1359,Z1359⟩,⟨(R u39 Z1978 39),Z5352,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3875,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1462 u124 124),Z4961,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2186,Z5512,Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z7028,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2989,Z7084,(R u65 Z23 65)⟩,⟨Z900,Z4080,Z900,Z900⟩,⟨(R u93 Z1487 93),Z4997,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2223,Z5552,Z2223,Z2223⟩⟩,⟨⟨(R Z188 u72 72),Z3320,(R (R Z7398 u16 16) u80 80),(R Z188 u72 72)⟩,⟨(R u29 Z1056 29),Z4219,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1734,Z5122,Z1734,Z1734⟩,⟨(R u109 Z2315 109),Z5741,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z459,Z3539,Z7519,Z459⟩,⟨(R u29 Z1255 29),Z4430,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1861,Z5248,Z1861,Z1861⟩,⟨(R u113 Z2513 113),Z6579,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3718,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1394,Z4676,Z1394,Z1394⟩,⟨(R u8 Z2043 8),Z5410,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2744,(R (R Z6902 u16 16) u80 80),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3044 127),Z7146,(R u1 Z41 1)⟩,⟨Z936,Z4126,Z936,Z936⟩,⟨(R u29 Z1508 29),Z5037,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2244,Z5602,Z2244,Z2244⟩⟩,⟨⟨(R u8 Z250 8),Z3394,(R (R Z7420 u16 16) u80 80),(R u8 Z250 8)⟩,⟨(R Z1119 u24 24),Z4274,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1770 39),Z5151,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2337 45),Z5841,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z500,Z3589,Z7691,Z500⟩,⟨Z1318,Z4495,Z1318,Z1318⟩,⟨Z1924,Z5280,Z1924,Z1924⟩,⟨(R u49 Z2530 49),Z6745,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3761,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1418,Z4919,Z1418,Z1418⟩,⟨Z2133,Z5444,Z2133,Z2133⟩,⟨(R u120 Z2774 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3067 60),Z7206,(R u1 Z89 1)⟩,⟨Z992,Z4151,Z992,Z992⟩,⟨(R u29 Z1555 29),Z5071,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2264,Z5645,Z2264,Z2264⟩⟩,⟨⟨(R Z299 u72 72),Z3455,(R (R Z7450 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1161,Z4330,Z1161,Z1161⟩,⟨Z1826,Z5198,Z1826,Z1826⟩,⟨(R u45 Z2386 45),Z6117,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z531,Z3635,Z7733,Z531⟩,⟨Z1346,Z4533,Z1346,Z1346⟩,⟨Z1961,Z5330,Z1961,Z1961⟩,⟨(R u49 Z2579 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z695 u16 16),Z3823,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,Z4941,Z1440,Z1440⟩,⟨Z2166,Z5474,Z2166,Z2166⟩,⟨(R u120 Z2869 120),Z6990,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3206 u125 125) u128 128),(R (R Z7293 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1022 88),Z4184,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5095,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2294 u124 124),Z5693,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3500,(R (R Z7469 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1186,Z4376,Z1186,Z1186⟩,⟨Z1845,Z5222,Z1845,Z1845⟩,⟨Z2472,(R (R Z6318 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z559,Z3674,Z7784,Z559⟩,⟨Z1368,Z4595,Z1368,Z1368⟩,⟨(R u39 Z1987 39),Z5364,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u60 Z2648 60),Z6842,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z768,Z3881,Z768,Z768⟩,⟨(R u29 Z1468 29),Z4968,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2193,Z5519,Z2193,Z2193⟩,⟨(R u113 Z2934 113),Z7057,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2993 u124 124),Z7099,(R u65 Z27 65)⟩,⟨Z907,Z4088,Z907,Z907⟩,⟨(R u93 Z1493 93),Z5005,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2231,Z5567,Z2231,Z2231⟩⟩,⟨⟨(R Z192 u72 72),Z3333,(R (R Z7404 u16 16) u80 80),(R Z192 u72 72)⟩,⟨(R u93 Z1077 93),Z4235,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1749,Z5129,Z1749,Z1749⟩,⟨(R u109 Z2321 109),Z5759,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z475,Z3563,Z7578,Z475⟩,⟨(R u29 Z1267 29),Z4443,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1865,Z5258,Z1865,Z1865⟩,⟨(R u113 Z2517 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z593,Z3724,Z593,Z593⟩,⟨Z1406,Z4703,Z1406,Z1406⟩,⟨(R u120 Z2068 120),Z5422,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2755 u56 56),Z6910,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 Z3055 60),Z7180,(R u1 Z45 1)⟩,⟨Z959,Z4132,Z959,Z959⟩,⟨(R u93 Z1528 93),Z5049,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2249,Z5610,Z2249,Z2249⟩⟩,⟨⟨(R u8 Z263 8),Z3410,(R (R Z7436 u16 16) u80 80),(R u8 Z263 8)⟩,⟨(R u88 Z1125 88),Z4294,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1813 u103 103),Z5159,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2357 109),Z5986,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z504,Z3595,Z7697,Z504⟩,⟨Z1328,Z4514,Z1328,Z1328⟩,⟨Z1940,Z5296,Z1940,Z1940⟩,⟨(R u113 Z2550 113),Z6761,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3765,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1422 60),Z4924,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2150,Z5452,Z2150,Z2150⟩,⟨Z2780,Z6949,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u60 Z3071 60) 64),Z7240,(R u1 Z100 1)⟩,⟨Z999,Z4156,Z999,Z999⟩,⟨(R u29 Z1567 29),Z5078,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2273,Z5658,Z2273,Z2273⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3462,(R (R Z7455 u16 16) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z1169 u24 24),Z4336,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1830,Z5203,Z1830,Z1830⟩,⟨(R u109 Z2409 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z542,Z3642,Z7738,Z542⟩,⟨Z1350,Z4546,Z1350,Z1350⟩,⟨Z1968,Z5335,Z1968,Z1968⟩,⟨(R u113 Z2602 113),Z6795,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z718 u80 80),Z3858,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1445,Z4950,Z1445,Z1445⟩,⟨Z2176,Z5488,Z2176,Z2176⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7002,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u127 Z3255 127),(R (R Z7299 u16 16) u80 80),(R u8 Z146 8)⟩,⟨(R u88 Z1027 88),Z4196,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5102,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2300 45),Z5710,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3508,(R (R Z7476 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1200,Z4383,Z1200,Z1200⟩,⟨Z1849,Z5226,Z1849,Z1849⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6337 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z563,Z3680,Z7809,Z563⟩,⟨Z1381,Z4603,Z1381,Z1381⟩,⟨(R u39 Z1999 39),Z5375,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2666 120),Z6856,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4055,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1472 29),Z4973,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2209,Z5527,Z2209,Z2209⟩,⟨(R u60 Z2947 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2997,Z7122,(R u65 Z31 65)⟩,⟨Z924,Z4101,Z924,Z924⟩,⟨Z1500,Z5014,Z1500,Z1500⟩,⟨Z2236,Z5579,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z221 65),Z3341,(R (R Z7408 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1095,Z4254,Z1095,Z1095⟩,⟨Z1755,Z5138,Z1755,Z1755⟩,⟨Z2329,Z5777,Z2329,Z2329⟩⟩,⟨⟨Z486,Z3569,Z7586,Z486⟩,⟨(R u93 Z1292 93),Z4451,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1869,Z5263,Z1869,Z1869⟩,⟨Z2522,Z6732,Z2522,Z2522⟩⟩,⟨⟨Z600,Z3737,Z600,Z600⟩,⟨Z1410,Z4908,Z1410,Z1410⟩,⟨Z2083,Z5429,Z2083,Z2083⟩,⟨(R u120 Z2762 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3059 60) 64),(R (R Z7192 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z970,Z4138,Z970,Z970⟩,⟨(R u93 Z1532 93),Z5060,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2253,Z5618,Z2253,Z2253⟩⟩,⟨⟨Z290,Z3432,(R (R Z7440 u16 16) u80 80),Z290⟩,⟨(R u88 Z1133 88),Z4308,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1818,Z5176,Z1818,Z1818⟩,⟨(R u109 Z2361 109),Z6033,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z508,Z3615,Z7706,Z508⟩,⟨Z1335,Z4519,Z1335,Z1335⟩,⟨Z1947,Z5318,Z1947,Z1947⟩,⟨(R u113 Z2554 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3793,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),Z4928,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2157,Z5458,Z2157,Z2157⟩,⟨(R u39 Z2806 39),Z6961,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3124 29) 45),Z7245,(R u65 Z115 65)⟩,⟨Z1009,Z4166,Z1009,Z1009⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5083,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2281,Z5667,Z2281,Z2281⟩⟩,⟨⟨Z343,Z3467,(R (R Z7459 u16 16) u80 80),Z343⟩,⟨(R Z1173 u24 24),Z4350,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1834,Z5210,Z1834,Z1834⟩,⟨(R u109 Z2421 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z546,Z3652,Z7748,Z546⟩,⟨Z1355,Z4556,Z1355,Z1355⟩,⟨Z1973,Z5343,Z1973,Z1973⟩,⟨(R u113 Z2612 113),Z6807,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z722,Z3866,Z722,Z722⟩,⟨Z1453,Z4956,Z1453,Z1453⟩,⟨Z2182,Z5501,Z2182,Z2182⟩,⟨(R (R u120 Z2887 120) u128 128),Z7013,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7323,(R u8 Z158 8)⟩,⟨Z1031,Z4202,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2306 45),Z5718,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3514,(R (R Z7481 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4402,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1853,Z5233,Z1853,Z1853⟩,⟨(R u49 Z2505 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z568,Z3688,Z7840,Z568⟩,⟨Z1385,Z4616,Z1385,Z1385⟩,⟨(R u39 Z2003 39),Z5383,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2682 49),Z6866,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4067,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),Z4980,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2213,Z5535,Z2213,Z2213⟩,⟨(R u60 Z2958 60),(R (R Z7074 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z2978,(R (R Z7079 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4075,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),Z4991,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2219,Z5544,Z2219,Z2219⟩⟩,⟨⟨Z181,(R u64 (R u60 Z3283 60) 64),Z7362,Z181⟩,⟨Z1039,Z4212,Z1039,Z1039⟩,⟨Z1723,Z5117,Z1723,Z1723⟩,⟨(R u45 Z2312 45),Z5733,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3533,Z7498,(R u65 Z446 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4422,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1858,Z5242,Z1858,Z1858⟩,⟨(R u113 Z2510 113),Z6521,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z581,Z3713,Z581,Z581⟩,⟨Z1391,Z4666,Z1391,Z1391⟩,⟨(R u39 Z2035 39),Z5401,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2720 113),Z6893,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3038 127),Z7137,(R u1 Z37 1)⟩,⟨Z932,Z4122,Z932,Z932⟩,⟨(R u29 Z1505 29),Z5024,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2241,Z5598,Z2241,Z2241⟩⟩,⟨⟨Z244,Z3361,(R (R Z7416 u16 16) u80 80),Z244⟩,⟨(R Z1116 u24 24),Z4266,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1762,Z5146,Z1762,Z1762⟩,⟨(R u45 Z2334 45),Z5805,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z497,Z3577,Z7688,Z497⟩,⟨Z1310,Z4471,Z1310,Z1310⟩,⟨(R u109 Z1906 109),Z5275,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2527 49),Z6740,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z611,Z3758,Z611,Z611⟩,⟨Z1415,Z4914,Z1415,Z1415⟩,⟨(R u109 Z2115 109),Z5438,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2771 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3064 60) 64),(R (R Z7197 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z988,Z4147,Z988,Z988⟩,⟨Z1552,Z5066,Z1552,Z1552⟩,⟨(R u60 Z2259 60),Z5633,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z296 u72 72),Z3451,(R (R Z7446 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1146,Z4326,Z1146,Z1146⟩,⟨Z1823,Z5194,Z1823,Z1823⟩,⟨Z2382,Z6105,Z2382,Z2382⟩⟩,⟨⟨Z518,Z3620,Z7720,Z518⟩,⟨Z1343,Z4530,Z1343,Z1343⟩,⟨Z1954,Z5327,Z1954,Z1954⟩,⟨Z2574,(R (R Z6786 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z692 u16 16),Z3813,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1431 60),Z4937,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2162,Z5467,Z2162,Z2162⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6982,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3201,Z7258,(R u65 Z126 65)⟩,⟨Z1017,Z4172,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5091,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2291 u124 124),Z5678,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3495,(R (R Z7465 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 Z1180 88),Z4370,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1839,Z5216,Z1839,Z1839⟩,⟨(R u64 Z2452 64),(R (R Z6313 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z555,Z3660,Z7770,Z555⟩,⟨Z1360,Z4582,Z1360,Z1360⟩,⟨(R u39 Z1980 39),Z5353,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z748 u16 16),Z3876,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1463 u124 124),Z4964,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2187,Z5514,Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2990,Z7089,(R u65 Z24 65)⟩,⟨Z901,Z4083,Z901,Z901⟩,⟨(R u93 Z1489 93),Z5000,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2224,Z5553,Z2224,Z2224⟩⟩,⟨⟨(R Z189 u72 72),Z3325,(R (R Z7400 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u29 Z1057 29),Z4227,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,Z5125,Z1735,Z1735⟩,⟨(R u109 Z2317 109),Z5745,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z465,Z3540,Z7526,Z465⟩,⟨(R u29 Z1260 29),Z4431,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1862,Z5249,Z1862,Z1862⟩,⟨(R u113 Z2514 113),Z6589,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3719,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1395,Z4686,Z1395,Z1395⟩,⟨(R u8 Z2045 8),Z5418,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2752,Z6906,Z2752,Z2752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3049 u124 124),Z7152,(R u1 Z42 1)⟩,⟨Z941,Z4128,Z941,Z941⟩,⟨(R u29 Z1509 29),Z5040,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2245 60),Z5603,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u8 Z258 8),Z3395,(R (R Z7421 u16 16) u80 80),(R u8 Z258 8)⟩,⟨(R Z1121 u24 24),Z4275,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1789,Z5152,Z1789,Z1789⟩,⟨(R u45 Z2338 45),Z5845,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z501,Z3591,Z7692,Z501⟩,⟨Z1321,Z4496,Z1321,Z1321⟩,⟨Z1930,Z5283,Z1930,Z1930⟩,⟨(R u49 Z2531 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z615,Z3762,Z615,Z615⟩,⟨Z1419,Z4921,Z1419,Z1419⟩,⟨Z2136,Z5445,Z2136,Z2136⟩,⟨(R u120 Z2775 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u60 Z3068 60),Z7208,(R u1 Z90 1)⟩,⟨Z993,Z4152,Z993,Z993⟩,⟨(R u29 Z1556 29),Z5073,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2269,Z5653,Z2269,Z2269⟩⟩,⟨⟨Z300,Z3456,(R (R Z7451 u16 16) u80 80),Z300⟩,⟨Z1165,Z4331,Z1165,Z1165⟩,⟨Z1827,Z5199,Z1827,Z1827⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6139,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z536,Z3637,Z7734,Z536⟩,⟨Z1347,Z4534,Z1347,Z1347⟩,⟨Z1962,Z5331,Z1962,Z1962⟩,⟨(R u49 Z2588 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z696,Z3830,Z696,Z696⟩,⟨Z1441,Z4942,Z1441,Z1441⟩,⟨Z2173,Z5475,Z2173,Z2173⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6995,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3207 u125 125) u128 128),(R (R Z7294 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1023,Z4190,Z1023,Z1023⟩,⟨(R u88 Z1637 88),Z5096,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2297 45),Z5696,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3503,(R (R Z7471 u16 16) u80 80),(R u8 Z360 8)⟩,⟨Z1187,Z4378,Z1187,Z1187⟩,⟨Z1846,Z5223,Z1846,Z1846⟩,⟨(R Z2482 u128 128),(R (R Z6321 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z560,Z3675,Z7797,Z560⟩,⟨Z1369,Z4596,Z1369,Z1369⟩,⟨(R u39 Z1989 39),Z5367,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2651 u56 56),Z6848,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z771 u80 80),Z4050,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1469 29),Z4969,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2197,Z5521,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z7061,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2994 u124 124),Z7101,(R u65 Z28 65)⟩,⟨Z908,Z4094,Z908,Z908⟩,⟨(R u93 Z1494 93),Z5006,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2232,Z5570,Z2232,Z2232⟩⟩,⟨⟨(R Z193 u72 72),Z3335,(R (R Z7405 u16 16) u80 80),(R Z193 u72 72)⟩,⟨(R u93 Z1082 93),Z4236,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z5132,Z1750,Z1750⟩,⟨(R u109 Z2322 109),Z5769,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z476,Z3564,Z7580,Z476⟩,⟨(R u93 Z1281 93),Z4446,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u113 Z2518 113),Z6717,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z594,Z3726,Z594,Z594⟩,⟨Z1407,Z4704,Z1407,Z1407⟩,⟨(R u120 Z2070 120),Z5424,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2757 u56 56),Z6914,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3056 60),(R (R Z7188 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z960,Z4134,Z960,Z960⟩,⟨(R u93 Z1529 93),Z5057,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2250 60),Z5611,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z267,Z3417,(R (R Z7437 u16 16) u80 80),Z267⟩,⟨Z1127,Z4296,Z1127,Z1127⟩,⟨(R Z1814 u103 103),Z5160,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2358 109),Z5990,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z505,Z3596,Z7698,Z505⟩,⟨Z1329,Z4515,Z1329,Z1329⟩,⟨Z1943,Z5298,Z1943,Z1943⟩,⟨(R u113 Z2551 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3767,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1423 60),Z4925,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2151,Z5454,Z2151,Z2151⟩,⟨Z2785,Z6952,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z3072 60),Z7241,(R u1 Z102 1)⟩,⟨Z1003,Z4162,Z1003,Z1003⟩,⟨(R u93 Z1580 93),Z5079,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2275,Z5661,Z2275,Z2275⟩⟩,⟨⟨(R u39 Z316 39),Z3463,(R (R Z7456 u16 16) u80 80),(R u39 Z316 39)⟩,⟨(R Z1170 u24 24),Z4343,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1831,Z5206,Z1831,Z1831⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6297 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z543,Z3644,Z7739,Z543⟩,⟨Z1351,Z4547,Z1351,Z1351⟩,⟨Z1969,Z5338,Z1969,Z1969⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z719 u80 80),Z3860,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1447,Z4953,Z1447,Z1447⟩,⟨Z2177,Z5489,Z2177,Z2177⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7006,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7300 u16 16) u80 80),(R u8 Z147 8)⟩,⟨(R u88 Z1028 88),Z4198,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5103,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2302 45),Z5711,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3509,(R (R Z7477 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u88 Z1229 88),Z4386,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1850,Z5228,Z1850,Z1850⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6338 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z564,Z3682,Z7820,Z564⟩,⟨Z1382,Z4604,Z1382,Z1382⟩,⟨(R u39 Z2000 39),Z5376,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u120 Z2667 120),Z6857,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z776,Z4056,Z776,Z776⟩,⟨(R u29 Z1473 29),Z4974,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2210,Z5530,Z2210,Z2210⟩,⟨(R u60 Z2950 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2998 u124 124),Z7125,(R u65 Z32 65)⟩,⟨Z926,Z4103,Z926,Z926⟩,⟨(R u29 Z1501 29),Z5015,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2237,Z5587,Z2237,Z2237⟩⟩,⟨⟨(R u65 Z226 65),Z3351,(R (R Z7409 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1101,Z4256,Z1101,Z1101⟩,⟨Z1756,Z5139,Z1756,Z1756⟩,⟨(R u45 Z2330 45),Z5781,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z489,Z3570,Z7589,Z489⟩,⟨(R u93 Z1293 93),Z4452,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1870,Z5266,Z1870,Z1870⟩,⟨(R u49 Z2523 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z601,Z3738,Z601,Z601⟩,⟨Z1411,Z4909,Z1411,Z1411⟩,⟨(R u45 Z2084 45),Z5432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2763 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z3060 60),(R (R Z7193 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z983,Z4139,Z983,Z983⟩,⟨(R u93 Z1533 93),Z5061,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2254 60),Z5619,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z291,Z3433,(R (R Z7441 u16 16) u80 80),Z291⟩,⟨(R u88 Z1134 88),Z4314,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1819,Z5178,Z1819,Z1819⟩,⟨(R u109 Z2362 109),Z6035,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z509,Z3616,Z7707,Z509⟩,⟨Z1336,Z4520,Z1336,Z1336⟩,⟨Z1948,Z5320,Z1948,Z1948⟩,⟨(R u113 Z2555 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3794,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1427,Z4930,Z1427,Z1427⟩,⟨Z2158,Z5459,Z2158,Z2158⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6963,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3158,Z7248,(R u65 Z116 65)⟩,⟨(R Z1010 u24 24),Z4167,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1590 93),Z5086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2283,Z5670,Z2283,Z2283⟩⟩,⟨⟨(R Z347 u72 72),Z3488,(R (R Z7461 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u88 Z1175 88),Z4351,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1835,Z5211,Z1835,Z1835⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6307 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z547,Z3653,Z7751,Z547⟩,⟨Z1356,Z4563,Z1356,Z1356⟩,⟨Z1974,Z5345,Z1974,Z1974⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨Z1456,Z4957,Z1456,Z1456⟩,⟨Z2183,Z5509,Z2183,Z2183⟩,⟨Z2893,Z7019,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u127 (R Z3263 u125 125) 127),Z7324,(R u8 Z159 8)⟩,⟨(R u88 Z1032 88),Z4206,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5109,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2307 45),Z5719,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z429,Z3527,(R (R Z7484 u16 16) u80 80),Z429⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4403,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1854,Z5236,Z1854,Z1854⟩,⟨(R u113 Z2506 113),Z6351,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z573,Z3707,Z573,Z573⟩,⟨Z1386,Z4651,Z1386,Z1386⟩,⟨Z2030,Z5384,Z2030,Z2030⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4068,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1478 29),Z4981,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2214,Z5536,Z2214,Z2214⟩,⟨(R u60 Z2959 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42541 ok42541)
