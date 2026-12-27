import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s31978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 1135001675037114412) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 882802294390292528) (lf 1925349) (lf 1925349))) (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 963882483530252364) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 7822230229749414133804) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 7305793433487435923464) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 8855301943827497320592) (lf 7379409277394614468624) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 9150503900445091135552) (lf 14295916691) (lf 14295916691)) (node (lf 16175177905) (lf 7305658328797149446158) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 1405189058732695604) (lf 116559775957036) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900403601495457864) (lf 1044920335097200652) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528306077785) (lf 8707655926492527198244) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1080959575597277230) (lf 11208532105) (lf 11208532105)) (node (lf 1728707) (lf 7527082315773431414812) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 972885282054144068) (lf 7852597349) (lf 7852597349))) (node (node (lf 900799099506311300) (lf 3162439) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91276186993368266130636814) (lf 1117009268907638868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052438445024641036) (lf 9150593961442522431532) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930637) (lf 6124985642184786214924) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187981) (lf 878297594512916496) (lf 1187981) (lf 1187981)) (node (lf 64324987297813) (lf 7527082309176361648144) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237829) (lf 8265096220299510841420) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905641320661) (lf 7305739393590442262542) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14832345237) (lf 783715955829489692) (lf 14832345237) (lf 14832345237)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 1071941932995690510) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 7969876242132420296752) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 4630814725) (lf 4630814725)) (node (lf 15637815433) (lf 1008913531129298998) (lf 15637815433) (lf 15637815433)) (node (lf 8412670170696942895236) (lf 9150593952646429409308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1071984265065775208) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3539287) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 1135030262339436640) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663119) (lf 7896107279136445759534) (lf 1663119) (lf 1663119)) (node (lf 139104127393965) (lf 8707836057283482812428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465171) (lf 1134996725959720976) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 9298275985030361579536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 9298276029010826690656) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618382004) (lf 8560262105793049591822) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15100797085) (lf 774708756708950046) (lf 15100797085) (lf 15100797085)) (node (lf 4094074909) (lf 138550679928886) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 792716006044074006) (lf 8389402717) (lf 8389402717)) (node (lf 139104597409980) (lf 9002902928456405270596) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 1080969474624847936) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 7896125284738862252062) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 7231799291609604079624) (lf 15638257831) (lf 15638257831))) (node (node (lf 25839664226315) (lf 3309929) (lf 25839664226315) (lf 25839664226315)) (node (lf 11215908654132681342992) (lf 98965710602256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1974497) (lf 8855301945472603127860) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248516) (lf 13087719478) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 7305658333195195957270) (lf 16577880279) (lf 16577880279))) (node (node (lf 1351843) (lf 878297596391964716) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135)) (lf 8121098305)))) (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 10846928735012479320070) (lf 864786790463569966) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575601) (lf 6641539521041959993372) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 1062946279485440048) (lf 1925351) (lf 1925351))) (node (node (lf 40133315338245) (lf 3506491) (lf 40133315338245) (lf 40133315338245)) (node (lf 8707655931444491223180) (lf 1080976068271767619) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638143177) (lf 7896071249239915102252) (lf 15638143177) (lf 15638143177)) (node (lf 16712081641) (lf 9076680864566774104072) (lf 16712081641) (lf 16712081641))) (node (node (lf 1225005488064806920) (lf 3383707) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12282405043) (lf 7084324422609508073488) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 8855401031261475225664) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8781397854696597929998) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286299) (lf 16107724912) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 136350985551916) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 1107970729880502284) (lf 119311441764553) (lf 119311441764553)) (node (lf 8120901689) (lf 7969885242734605287460) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 918833285130903604) (lf 15637815463) (lf 15637815463)) (node (lf 97926090784102505085681668) (lf 7896026204447548293148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1098986071620747332) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3293511) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1008923977362178134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601103884) (lf 9298276000423524368428) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630630956) (lf 8707538819708075819020) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11879456905) (lf 900799095143424016) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 7379517363785671557136) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 9298167931624653324364) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028069) (lf 9002839848374808018958) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572181645) (lf 864780749122306076) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 1007699) (lf 738675560972320788) (lf 1007699) (lf 1007699)) (node (lf 1121531562716496056) (lf 9002902917461288992816) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881714614408) (lf 1116992771199623222) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736542807803314182) (lf 7527046288075924013086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 1099008061853302892) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 1117024657037197379) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 8855355985369596788782) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 5534689832924518449166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981046450943836164) (lf 10469531676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 98966515908636) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 130852286586990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 9003056021156922195982) (lf 2023543) (lf 2023543))) (node (node (lf 12953297041) (lf 878307491057238046) (lf 12953297041) (lf 12953297041)) (node (lf 8389107741) (lf 117660629778496) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 972862741730230294) (lf 8389369933) (lf 8389369933)) (node (lf 2015470) (lf 9002983993249698086980) (lf 2015470) (lf 2015470)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416781) (lf 1116998268757762112) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 9150593953745941037086) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 7305649318299359805448) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961376916589078724614) (lf 3244397) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879702701) (lf 112159850332176) (lf 11879702701) (lf 11879702701)) (node (lf 16175079629) (lf 8265096207105371308084) (lf 16175079629) (lf 16175079629)) (node (lf 62129856913457) (lf 8781325797102559870990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 112160789856286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270018969750) (lf 1107970729612066824) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577650871) (lf 9002803823975835500566) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 138552156323916) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 1107975678689460260) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 900827139535339566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 9150296715071022415900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 882806692436803640) (lf 1990891) (lf 1990891))) (node (node (lf 1188989884648439812) (lf 3522881) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1433647) (lf 1135019269370642508) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 7896107278036934131756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 8560262102494514708488) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956873) (lf 13087408144) (lf 9731956873) (lf 9731956873)) (node (lf 16308953267) (lf 9150359758868735950864) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 9150593972437638709312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 7231916388498450808846) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 105564793733166) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930389) (lf 747682759824424974) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775554745) (lf 7305793449980110340134) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 1080962874132160564) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 7822320292945868685340) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626565) (lf 3440973) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015240155303) (lf 1135024762163740739) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758931085) (lf 7527091332868290822190) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639725) (lf 6494001588452941152268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82814444134824463330082835) (lf 918841536031588368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 9298023783451228373008) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406084) (lf 9298167936022699835476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205941) (lf 8560172033800502018062) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 1008913529384468508) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 138550545711156) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 891797948303196180) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 7969876246530466807864) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 918839882200670272) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 7895990176750040891422) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 1099009161364930670) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688749) (lf 1135039060579942512) (lf 62125695688749) (lf 62125695688749)) (node (lf 130855441318030) (lf 9150548926545760272430) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503521126143666995246) (lf 7305577264003856629774) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 112160655638556) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 698140414741495816) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538391) (lf 6493992585651732906004) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 105563720745104) (lf 1080953531370700830) (lf 105563720745104) (lf 105563720745104)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 747687708499165220) (lf 16980386013) (lf 16980386013)) (node (lf 16510730430) (lf 8781623065464292442182) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 90673421184014633310388236) (lf 1135014321366990912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 9298275992726942973982) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 7231916385199915925512) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671497359) (lf 3342703) (lf 10671497359) (lf 10671497359)) (node (lf 106114751783057) (lf 136349106503696) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101141137) (lf 9298239976024551850036) (lf 15101141137) (lf 15101141137)) (node (lf 7584194609) (lf 6493992582353198022670) (lf 7584194609) (lf 7584194609))) (node (node (lf 118208171532423) (lf 13690830915) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 136350046027806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 738675560435449868) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440393785) (lf 7969885235038023893014) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348927599370608674) (lf 963864884029186092) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 136353669906516) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877)) (lf 3293443)))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 1008901980485435427) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 7895981168451274506268) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1062950677531951160) (lf 1990819) (lf 1990819))) (node (node (lf 13490004103) (lf 3227973) (lf 13490004103) (lf 13490004103)) (node (lf 25841409253391) (lf 1008922877850550356) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 9150503889449974857772) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 9076770936559321677832) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879456911) (lf 774698305241579536) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412517) (lf 7895990169053459496976) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 9298276011418640646208) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 8707655914397899292686) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020038606860) (lf 711654507528044572) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499755) (lf 123156980039726) (lf 499755) (lf 499755)) (node (lf 1117015867454570696) (lf 891797947900542990) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238745) (lf 9076861025044543668262) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 878307492667850806) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 8265096193911231774748) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1044953871208480856) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458762415) (lf 1080987068958376032) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 7896071250339426730030) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 7969786150348663422988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 1080943082922860560) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9150503874056812068880) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 9298239994716249522262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 8560181040999756775438) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095703) (lf 1116978477548462108) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 120960373571738) (lf 1071941933398343700) (lf 120960373571738) (lf 120960373571738)) (node (lf 139104664527069) (lf 7969885260326791331908) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 963877535526600768) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8264961087021922041886) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7969624018563054534664) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980976582794) (lf 3309923) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 85771570872336) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679505) (lf 9150666020136072118318) (lf 1679505) (lf 1679505)) (node (lf 16175194287) (lf 6124994650483552600078) (lf 16175194287) (lf 16175194287))) (node (node (lf 954848892909928580) (lf 12080930868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730988573316399126) (lf 131951865233436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 828747552714588168) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 9002803822876323872788) (lf 16712130743) (lf 16712130743))) (node (node (lf 123158188507280) (lf 1134993975838007326) (lf 123158188507280) (lf 123158188507280)) (node (lf 12684992669) (lf 131954818023496) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 828752501791981604) (lf 14832803997) (lf 14832803997)) (node (lf 8389533793) (lf 9076861061328427384936) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 1117002671837872200) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 7895990184446622285868) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860044872) (lf 9002803816279254106120) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11745353871) (lf 3309943) (lf 11745353871) (lf 11745353871)) (node (lf 106114751766673) (lf 6641530507245635469328) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 9298167919530025418806) (lf 5839167571) (lf 5839167571)) (node (lf 16175194349) (lf 8560027918612425900046) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870386419851410) (lf 14362632278) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524816023607) (lf 100067101294636) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 828747552983023628) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440164409) (lf 9076689879462610255894) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11611185285) (lf 1080958479508570156) (lf 11611185285) (lf 11611185285)) (node (lf 1564855) (lf 136353804124246) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 1071947981182058534) (lf 843843) (lf 843843)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 1135014320024813612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 136355548954736) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 891809493645049904) (lf 1990885) (lf 1990885))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1008918473160097859) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 7896017206044386557996) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016101) (lf 7969876220142187741192) (lf 16712016101) (lf 16712016101))) (node (node (lf 26939175854089) (lf 3375485) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 6420241635954756255760) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 8855392024062220468288) (lf 16309215443) (lf 16309215443)) (node (lf 16175145137) (lf 7969741115451901263886) (lf 16175145137) (lf 16175145137))) (node (node (lf 237595) (lf 15033983072) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 117659287601196) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449987498056) (lf 1062934733606715404) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077753) (lf 9002803831672416895012) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 1135002774548742190) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 7822230220953321111580) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1135023662652096579) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124496039062568972) (lf 9298167914032467279916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930605) (lf 6493920523659648335884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879456909) (lf 864780748316999696) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 7822230214356251344912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 8855401037858544992332) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641320629) (lf 7969822180245194080270) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12684861581) (lf 783712101566103580) (lf 12684861581) (lf 12684861581)) (node (lf 1548467) (lf 105565196386356) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1098963530759962638) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933496) (lf 8560172052492199690288) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 15637880969) (lf 1080963977066709046) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172895966150788) (lf 9298167905236374257692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1099005862830047336) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 3211609) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 1135030259721961539) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958087) (lf 8855337970971087274030) (lf 1958087) (lf 1958087)) (node (lf 9298240007368016167116) (lf 8707908114877520871436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190509587) (lf 1134986279256612880) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 86871887822876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9298276037806919712880) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150688575524852891828) (lf 9002983963562884136974) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12953313425) (lf 819744752982736926) (lf 12953313425) (lf 12953313425)) (node (lf 8389107765) (lf 109964048269376) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 828747553654112278) (lf 6510321693) (lf 6510321693)) (node (lf 139104597278908) (lf 8560262135479863541828) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 1080969471201927232) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 8855401012569777553438) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 7305586267904576503816) (lf 16577847527) (lf 16577847527))) (node (node (lf 25839664226311) (lf 3342697) (lf 25839664226311) (lf 25839664226311)) (node (lf 11216124826914795126800) (lf 100065222246416) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843345) (lf 9150449850652492824628) (lf 1843345) (lf 1843345)) (node (lf 62129856946281) (lf 7969669057857863204878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 98966650126366) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068102) (lf 1062934733338279944) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577880247) (lf 6789194535126662774806) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 864785697394393132) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 123158993305676) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079)) (lf 8120967233)))) (node (node (node (node (lf 548871) (lf 3195149) (lf 548871) (lf 548871)) (node (lf 10847144912193109418018) (lf 900815587817930787) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953559225) (lf 7895918118056491204636) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887))) (node (node (lf 1188959098322862084) (lf 3350935) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488486540) (lf 1117004868713644108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270217) (lf 8855301941074556616748) (lf 14564270217) (lf 14564270217)) (node (lf 16175145161) (lf 7969885227341442498568) (lf 16175145161) (lf 16175145161))) (node (node (lf 1225005488064790536) (lf 107214463729699) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12148170899) (lf 7379472327789397770256) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 9150548936441364922432) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 9002758783581515202574) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302683) (lf 16644333688) (lf 1302683) (lf 1302683)) (node (lf 16711622839) (lf 138550008840236) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 698139315632504846) (lf 136903762043093) (lf 136903762043093)) (node (lf 66527500640313) (lf 9076861023945032040484) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 954870335466537012) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 8264961085922410414108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1107993270875504708) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1080981565829988419) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980293) (lf 7527082325669036064814) (lf 13758980293) (lf 13758980293)) (node (lf 110016382146554406048989228) (lf 6493992581253686394892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1450129) (lf 900809545336029200) (lf 1450129) (lf 1450129)) (node (lf 99517816152213) (lf 7379562399781945344016) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 9150666036628746534988) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028053) (lf 9076626824669780443150) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414155484147122316) (lf 900827138327379996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 123157382692916) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 747682760227078164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121530463204868280) (lf 9003074054247129382960) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279761125512) (lf 1135007172595253302) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217821732469624815622) (lf 7895981169550786134046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1108015258624950299) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 3539291) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1117024662070427760) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 8265096203806836424750) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 6124985643284297842702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645083369476) (lf 13087506460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 100066027552796) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 698134917183275016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440148023) (lf 9076842997451894620174) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100780689) (lf 918821190502998046) (lf 15100780689) (lf 15100780689)) (node (lf 12953559221) (lf 123158187999296) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1044920335768289302) (lf 6241755165) (lf 6241755165)) (node (lf 16510730430) (lf 9076861041537218084932) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 9298167906335885885470) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 7969732104954111623176) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448974183116652550) (lf 3162479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 117657408552976) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101173905) (lf 8855446060660679245876) (lf 15101173905) (lf 15101173905)) (node (lf 7584210993) (lf 9002686725987477143566) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256632915856606773254) (lf 13422362691) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 117658348077086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 698136016963354636) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 7305739397988488773654) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078338053) (lf 918828887084204067) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 117661971955796) (lf 4228309023) (lf 4228309023)) (node (lf 15101305049) (lf 792724804284579878) (lf 15101305049) (lf 15101305049)) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 918829986595848227) (lf 12282355879) (lf 12282355879)) (node (lf 565315) (lf 6641602571436743295004) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 891813891691561016) (lf 1925315) (lf 1925315))) (node (node (lf 1188989885118226438) (lf 3547567) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941189316623) (lf 963886874261880899) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175328511995280900106) (lf 8855337969871575646252) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315742795) (lf 8707836055084459556872) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316511015049) (lf 702640711203520528) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 7084333429808762830864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 9298167925027583557696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019665060905138) (lf 7305703364793423233038) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 33537050976269) (lf 16912449603) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 112161863598126) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 792718756098211854) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 7969876236634862157862) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 1116991671687995444) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 8855337961075482624028) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1071965573368102982) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 1135024766928781398) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 7896026214343152943150) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 6789194529629104635916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 1008895936393117712) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 7527172381168909221904) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 9150593984532266614870) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641074869) (lf 8781532962685419290638) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 1080953531236483100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295240175770) (lf 105565330604086) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 972862741596012564) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 7969885253729721565240) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 954868679756505152) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 8264925058224903012382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 1108016360619688046) (lf 7449927719) (lf 7449927719))) (node (node (lf 6346382602072256233604) (lf 3473761) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622097) (lf 1135043456478969976) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679561) (lf 8855446057362144362542) (lf 1679561) (lf 1679561)) (node (lf 16175194347) (lf 7969660050658608447502) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626117) (lf 11544059948) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 738675560167014408) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538359) (lf 7305658332095684329492) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 123155906789520) (lf 1080950779504255006) (lf 123155906789520) (lf 123155906789520)) (node (lf 12685058221) (lf 112163608428616) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 792723697592205339) (lf 15101304989) (lf 15101304989)) (node (lf 8389599345) (lf 9002983994349209714758) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 918844288233209928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 6641611587432091074604) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605860044900) (lf 7305703361494888349704) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 12953460909) (lf 138548129792016) (lf 12953460909) (lf 12953460909)) (node (lf 16174882961) (lf 8265105215404137693238) (lf 16174882961) (lf 16174882961)) (node (lf 7584161841) (lf 7231862345302922264590) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 138549069316126) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 747682759690207244) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147497) (lf 8560181045397803286550) (lf 8121147497) (lf 8121147497))) (node (node (lf 10773348923200854310916) (lf 1008900885470511148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 138552693194836) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 972868789379727398) (lf 876645) (lf 876645)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008901980485607470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 8264916049926136627228) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1071957876786708536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 3260741) (lf 9731907717) (lf 9731907717)) (node (lf 61026049810471) (lf 1080980466318344259) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 8265105209906579554348) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 9076861008551869251592) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 878296495001272336) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 8855220860888101011472) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 7822338331533634011208) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 9002803819577788989454) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663780156267462668) (lf 774708756574732316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 131953073193006) (lf 516139) (lf 516139)) (node (lf 1117015867454554312) (lf 972862741193359374) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905641238713) (lf 8707691961886615994416) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 4630618117) (lf 4630618117)) (node (lf 15637717129) (lf 900827140072210486) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172896167502018) (lf 9150539909450900865052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1062968269717995608) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 1117015863829921888) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 8560081960708442816524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 1080971122617221136) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 8855401004873196158992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 9298276023513268551766) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 8707754993589701623822) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 855771350710796430) (lf 1134996726765027356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575901) (lf 123157516910646) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1098963531162615828) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 8560181070686570725444) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 8855301933377975222302) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 7231763262812585050120) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 86871082516496) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843401) (lf 9298239972726016966702) (lf 1843401) (lf 1843401)) (node (lf 1958123) (lf 6493929531958414721038) (lf 1958123) (lf 1958123))) (node (node (lf 954862087519248530) (lf 12080144436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 136349911810076) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 882790748243132424) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775440087) (lf 7969876226739257507860) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 123158188490896) (lf 783720896249823267) (lf 123158188490896) (lf 123158188490896)) (node (lf 16980091053) (lf 136352864600136) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 882795697320525860) (lf 16980353229) (lf 16980353229)) (node (lf 8389533761) (lf 9076870070726705397868) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 1135017070347386952) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 8264925065921484406828) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860028488) (lf 7231952413996934955016) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 6420178585566483398790) (lf 3342711) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132504104607917) (lf 7379400270195359711248) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933395) (lf 7822338327135587500096) (lf 5704933395) (lf 5704933395)) (node (lf 16175194345) (lf 6494001589552452780046) (lf 16175194345) (lf 16175194345))) (node (node (lf 963870385950048390) (lf 14362001475) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023605) (lf 105564659515436) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 882790748511567884) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131113) (lf 9076861016248450646038) (lf 8121131113) (lf 8121131113))) (node (node (lf 15369347237) (lf 1080958476085649452) (lf 15369347237) (lf 15369347237)) (node (lf 12819226783) (lf 138552827412566) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 1107976778201088038) (lf 843811) (lf 843811)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 819750800632234030) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 138554572243056) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 972874286937866288) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3440955) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1008918479804039244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502109321) (lf 9297969755648862617644) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 8560172030501967134728) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 3391869) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 6641602564839673528336) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9150539929242110165056) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 8560036925811680657422) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 253979) (lf 16107462768) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 123156845821996) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987481672) (lf 1071941932861472780) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8121032793) (lf 7305793448880598712356) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 819754099167117364) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 7896017197248293535772) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1062957274601717828) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3227975) (lf 5033287691) (lf 5033287691)) (node (lf 91277957880799342247591950) (lf 1135023667417153620) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601153036) (lf 9150666019036560490540) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722466349) (lf 7231790286609372577804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11879456905) (lf 864770297789153296) (lf 11879456905) (lf 11879456905)) (node (lf 93091568025198314593337364) (lf 8855247882485865283600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 9298122895628379537484) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576213) (lf 8560117990604973473806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832345229) (lf 810733699330375708) (lf 14832345229) (lf 14832345229)) (node (lf 1548459) (lf 109963242962996) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 1107970730014720014) (lf 778315) (lf 778315)) (node (lf 1121531563521802424) (lf 7969885249331675054128) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 1080963973643788342) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 9298239962830412316700) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1108013062084804712) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3277145) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651750) (lf 1135030264486920288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1630351) (lf 7896125293534955274286) (lf 1630351) (lf 1630351)) (node (lf 9298240007368016167084) (lf 9003074034455920082956) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 85221278965768) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 9076770939857856561166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15100797073) (lf 864780749256523806) (lf 15100797073) (lf 15100797073)) (node (lf 4094009373) (lf 112163071557696) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 882790749182656534) (lf 6241820749) (lf 6241820749)) (node (lf 139104060407996) (lf 8707836088069808390212) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 1080971125838446656) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 9150548917749667250206) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7969669054559328321544) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3178861) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124835161333678096) (lf 105562780467216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1974417) (lf 9298023803242437673012) (lf 1974417) (lf 1974417)) (node (lf 62129856946225) (lf 8559964868217642598414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 105563719991326) (lf 135801968320663) (lf 135801968320663)) (node (lf 972895731106496662) (lf 1071941932593037320) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 7231916392896497319958) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400995) (lf 864785690951942188) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 131955086458956) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815)) (lf 7584096321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 900815593925050414) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559217) (lf 8264852999531353325596) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 1098975076504469552) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 1117004865827602499) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012041) (lf 7527172396562072010796) (lf 15638012041) (lf 15638012041)) (node (lf 16712016073) (lf 8560181037701221892104) (lf 16712016073) (lf 16712016073))) (node (node (lf 9731956877) (lf 10939924496) (lf 9731956877) (lf 9731956877)) (node (lf 16308936883) (lf 7822194185559232315408) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 9298122889031309770816) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 9076545759876487626766) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 16643981379) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 98967723868206) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930391) (lf 698140415144149006) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 7305703377987562766374) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 963869282075697204) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 7896071240443822080028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 972886381565771846) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 1080981571400237142) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738501) (lf 7896017207143898185774) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 6789140486433576091660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 900799095143686160) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 8855301925681393827856) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 9298239989218691383372) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028021) (lf 7305793436785970806798) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 918820090991370268) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 792718756500865044) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 9076861030542101807152) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230536) (lf 1135007169977540662) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504384708614) (lf 8264916051025648255006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1108015261108060268) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 3318163) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 1135039058432458864) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 8265105211006091182126) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 6493920524759159963662) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981059645553156100) (lf 10940039198) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65424767508519) (lf 105563585773596) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 698136016694919176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113038991888536552793096246) (lf 9076861011850404134926) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15101075613) (lf 963857187447791646) (lf 15101075613) (lf 15101075613)) (node (lf 12953559213) (lf 131954281152576) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885)) (node (lf 2015422) (lf 8560262136579375169606) (lf 2015422) (lf 2015422)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 4765048839) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 1135012670153392192) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 9150666011339979096094) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 3244399) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953460911) (lf 123154966773776) (lf 12953460911) (lf 12953460911)) (node (lf 16174915729) (lf 9150593965840568942644) (lf 16174915729) (lf 16174915729)) (node (lf 7584194665) (lf 9076473702282449567758) (lf 7584194665) (lf 7584194665))) (node (node (lf 10256777044238822162438) (lf 13423370312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 123155906297886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 698139315498287116) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 918828892922937388) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 123159530176596) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 828753601303609382) (lf 1843421) (lf 1843421)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 918829986596020270) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 7379472334386467536924) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 972878684984377400) (lf 1925283) (lf 1925283))) (node (node (lf 1188989885118226436) (lf 3178821) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 61026184060967) (lf 963886881576763476) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679563) (lf 7896125292435443646508) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 8781623031379431981064) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956873) (lf 711647910458277904) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 7379481334988652527632) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9150666030031676768320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 7969786151448175050766) (lf 2007157) (lf 2007157))) (node (node (lf 10478020865789331144716) (lf 16913031292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1116998273120780468) (lf 116559910174766) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1008925627905638600) (lf 828747553117241358) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905775456441) (lf 7969885243834116915238) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 15637815461) (lf 1135006073083625524) (lf 15637815461) (lf 15637815461)) (node (lf 125907571875973) (lf 7896125283639350624284) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1098987171132375110) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3391829) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221927) (lf 1080987066810892384) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 8264961095818015064110) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 7231916387398939181068) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 7822320286348798918672) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 9298167937122211463254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 9076680867865308987406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 1080949679992627228) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667)) (node (lf 8389566573) (lf 9002983986652628320312) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 954870336271843392) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 7822230222052832739358) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 6493884492663606050824) (lf 7986798663) (lf 7986798663))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 1135043453861691459) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843405) (lf 9150593962542034059310) (lf 1843405) (lf 1843405)) (node (lf 16175194343) (lf 8559955861018387841038) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136348821) (lf 13087637548) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 747682759421771784) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 6789194534027151147028) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188507292) (lf 1116979577060089886) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 116561655005256) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 792723704772952100) (lf 14832804045) (lf 14832804045)) (node (lf 8389599329) (lf 9076861042636729712710) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 954873085252239432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 6715398563727063498796) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 7969786148149640167432) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 11879686289) (lf 6346382602065745772560) (lf 11879686289) (lf 11879686289)) (node (lf 16175079569) (lf 8855401025763917086774) (lf 16175079569) (lf 16175079569)) (node (lf 13577312605488510992432) (lf 7305649321597894688782) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 819742003734659206) (lf 14227767363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 792718755963994124) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440295513) (lf 8707754997987748134934) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10773348927598900822020) (lf 1008900880973979692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581247) (lf 123159664394326) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3358995) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 1008913530592428078) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 7895990175650529263644) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1107986673805738040) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3293509) (lf 13490004101) (lf 13490004101)) (node (lf 34637770711055) (lf 1080980471888609364) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 9150548925446248644652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 7969633027961332547596) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 7084360451406527102992) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 8855355999663247949896) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 9076590795872761413646) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537312397) (lf 774704902311346204) (lf 10537312397) (lf 10537312397)) (node (lf 417835) (lf 136351119769646) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1044920335231418382) (lf 778333) (lf 778333)) (node (lf 136905641107641) (lf 9002839867066505691184) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 2483200005) (lf 2483200005)) (node (lf 12416589961) (lf 918834384642531382) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 9150548916650155622428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1071975468972752984) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 1117015860944044099) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663175) (lf 8855301942174068244526) (lf 1663175) (lf 1663175)) (node (lf 139104127590605) (lf 8707655913298387664908) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161436819) (lf 1116982327450206224) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 9150666003643397701648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 8781541969884674048014) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671595665) (lf 1134992876326379548) (lf 10671595665) (lf 10671595665)) (node (lf 8389140541) (lf 131953610063926) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 738675561106538518) (lf 6510321749) (lf 6510321749)) (node (lf 139104664395965) (lf 8707755023276515573828) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 9150449838557864919070) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 7969633025762309292040) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 62125695672337) (lf 94567664025616) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974473) (lf 9298276001523035996206) (lf 1974473) (lf 1974473)) (node (lf 1958119) (lf 6789077437138304417806) (lf 1958119) (lf 1958119))) (node (node (lf 954862087049461892) (lf 12215148598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 138548935098396) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 891797947497889800) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 9076861015148939018260) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 138551887888456) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461)) (node (lf 8389402689) (lf 9076897092324469669996) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 954875276826345539) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 8855220876281263800364) (lf 14564270277) (lf 14564270277)) (node (lf 16712016103) (lf 7305739390291907379208) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8855139796094808195088) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 7896125303430559924288) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 6789149494732342476814) (lf 16175194289) (lf 16175194289))) (node (node (lf 963870386419851398) (lf 14362894422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405189058262908980) (lf 109962706092076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526963769429) (lf 891797947766325260) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131097) (lf 7305658340891777351716) (lf 8121131097) (lf 8121131097))) (node (node (lf 15369412773) (lf 1080971124496269356) (lf 15369412773) (lf 15369412773)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 828759098861748272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 864786796906020910) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575609) (lf 138555109113976) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131))) (node (node (lf 40133315338247) (lf 3473723) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709976289488486564) (lf 1080976071694614604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 8264961094718503436332) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 8707745983091911983112) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225005488064806924) (lf 3416479) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 3691405331) (lf 6715389541134645952528) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 8707610878401625505806) (lf 1990771) (lf 1990771))) (node (node (lf 221203) (lf 16107044931) (lf 221203) (lf 221203)) (node (lf 136901614297269) (lf 131952938975276) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509781) (lf 1098963530625744908) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121032761) (lf 7969876235535350530084) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335443) (lf 3162391) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 900827139937992756) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 8264952078723155656732) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1071964473856475204) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1008923970718318659) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 9298239971626505338924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 8559955859918876213260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187977) (lf 878307490117713936) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 9150395787665754980368) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 8855446073854818779212) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 8707691943194918322190) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832607389) (lf 819740898585133084) (lf 14832607389) (lf 14832607389)) (node (lf 1548443) (lf 112162266251316) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 698140415546802196) (lf 680011) (lf 680011)) (node (lf 9187586568371679461560) (lf 8560181059691454447664) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432230564) (lf 1080971125167358006) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027664485213765386246) (lf 6641602572536254922782) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 1071986464089030764) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651726) (lf 1117024659922944112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958031) (lf 8265060175009817395246) (lf 1958031) (lf 1958031)) (node (lf 8855504637150434525356) (lf 9076861010750892507148) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182836931262867980292) (lf 10940022812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 107762542403652) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 8707908115977032499214) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075615) (lf 864777994370547742) (lf 15101075615) (lf 15101075615)) (node (lf 8389107757) (lf 116561118134336) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 891797948437413910) (lf 6241820701) (lf 6241820701)) (node (lf 1139544861982818492) (lf 8781623064364780814404) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 1116998271643877440) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 8855446048566051340318) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 3195245) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11216124835161333661712) (lf 109960827043856) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101173961) (lf 8265060178308352278580) (lf 15101173961) (lf 15101173961)) (node (lf 7584211049) (lf 8707538820807587446798) (lf 7584211049) (lf 7584211049))) (node (node (lf 47830836371475) (lf 13087801408) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 109961766567966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068054) (lf 1098963530357309448) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781943) (lf 7305703369191469744150) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 878307491996762156) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 136353133035596) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1098968479434702884) (lf 1843297) (lf 1843297)) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 900815587818102830) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953526449) (lf 8855148809891132719132) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 1107982275759226928) (lf 1892515) (lf 1892515))) (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 1135019264605519939) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906121) (lf 7822320301741961707564) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063176) (lf 8707754990291166740488) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956877) (lf 9664225296) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 8855211853688846254096) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 8855446067257749012544) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 6789194530728616263694) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 16644595832) (lf 1269899) (lf 1269899)) (node (lf 136902151184565) (lf 100067235512366) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043081) (lf 738675560569667598) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775554777) (lf 9002803832771928522790) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 872488965) (lf 3440925) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 1008913530995081268) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 9150449837458353291292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 1117010363385823299) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480325) (lf 8264952088618760306734) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639757) (lf 9002749775282748817420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 900827137522073616) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 9150449830861283524624) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 9298276018015710412876) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 7969876223440722624526) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551816850382935736334) (lf 918841536836894748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466523) (lf 136351522422836) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 7305793459875714990136) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432214152) (lf 918839888039215168) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14430052551) (lf 9150359766565317345310) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 1108015258960576620) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189365777) (lf 1135039055815114819) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 8855401021365870575662) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 7231790287708884205582) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 10603749406) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 109961632350236) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 698139315229851656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130803) (lf 9076870019049658892302) (lf 16712130803) (lf 16712130803))) (node (node (lf 15101075601) (lf 1008913529518686238) (lf 15101075601) (lf 15101075601)) (node (lf 12953559197) (lf 136352327729216) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 1071941933532561430) (lf 15101305045) (lf 15101305045)) (node (lf 1949886) (lf 8707836089169320017990) (lf 1949886) (lf 1949886)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 1135012667535679552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 9298239963929923944478) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 7969741112153366380552) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 16174686383) (lf 131951059927056) (lf 16174686383) (lf 16174686383)) (node (lf 16175079625) (lf 9298167918430513791028) (lf 16175079625) (lf 16175079625)) (node (lf 62129722695729) (lf 6125057700878335901710) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171532435) (lf 13691543628) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 131951999451166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 698140415009931276) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393833) (lf 7969876227838769135638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773132750418740527108) (lf 918841537910636588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 131955623329876) (lf 12953575607) (lf 12953575607)) (node (lf 1843417) (lf 882796796832153638) (lf 1843417) (lf 1843417)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 963865983540813870) (lf 12282290311) (lf 12282290311)) (node (lf 614467) (lf 7527046286976412385308) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1044936279022436408) (lf 1990851) (lf 1990851))) (node (node (lf 9731907719) (lf 3195205) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060943) (lf 1008922871206674499) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 8265060173910305767468) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 9002983960264349253640) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187983) (lf 774708755769425936) (lf 1187983) (lf 1187983)) (node (lf 31339638579221) (lf 7527055287578597376016) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 9298239982621621616704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867093) (lf 8560081961807954444302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020038606868) (lf 734173611149213724) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499763) (lf 117659421818926) (lf 499763) (lf 499763)) (node (lf 1117015867454570708) (lf 882790748645785614) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775325369) (lf 8781541983078813581350) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 864791188510081078) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 8265060165114212745244) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3424597) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155279) (lf 1080987063388209219) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 8855256906177794457646) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 7305703363693911605260) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161191059) (lf 1080953530431176720) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 7896107262643771342864) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 9150666042126304673878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 7969885230639977381902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 1116982328255512604) (lf 10671546511) (lf 10671546511)) (node (lf 4362575925) (lf 112162400469046) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1062934734143586324) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9076861034940148318264) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 963875879145463872) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 7896017198347805163550) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 7231754255613330292744) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 3162467) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688721) (lf 1135043458626453624) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974477) (lf 9298167915131978907694) (lf 1974477) (lf 1974477)) (node (lf 1974511) (lf 6051207674188580175886) (lf 1974511) (lf 1974511))) (node (node (lf 810733704834072708) (lf 11678277678) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 792718755695558664) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 8707655917696434176020) (lf 16712130775) (lf 16712130775))) (node (node (lf 1008911880251736208) (lf 1134996726899245086) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 16980091061) (lf 117661166649416) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 792723702625468452) (lf 16980353237) (lf 16980353237)) (node (lf 8389599297) (lf 9076861052532334362712) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 1008916280780783688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 7822203208151649861676) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757368004680) (lf 8560081958509419560968) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671480967) (lf 3252619) (lf 10671480967) (lf 10671480967)) (node (lf 16174686381) (lf 6420169578360718196752) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069563076752) (lf 8855446061760190873654) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507192107241) (lf 7969732108252646506510) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963857191810515078) (lf 14228676692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 98967589650476) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 792710508485935116) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 8781541974282720559126) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12148121765) (lf 1008913530458210348) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1062940781927301158) (lf 827459) (lf 827459)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3424531) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 1080959579020197934) (lf 12416508069) (lf 12416508069)) (node (lf 1663171) (lf 8855220867485170778140) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490069641) (lf 3342661) (lf 13490069641) (lf 13490069641)) (node (lf 61026049777679) (lf 1117009263874179139) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 8855446056262632734764) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 8559928838321111941132) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 783705504496336912) (lf 11879456909) (lf 11879456909)) (node (lf 64325255864341) (lf 7379508356586416799760) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 8855392028460266979400) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 7231952417295469838350) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12684861589) (lf 878296495806578716) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558540946620442) (lf 138550143057966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 1062934733740933134) (lf 761939) (lf 761939)) (node (lf 136904835801273) (lf 7305793455477668479024) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 4630683653) (lf 4630683653)) (node (lf 15637881009) (lf 1008906378532118582) (lf 15637881009) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 8855446047466539712540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1062977065811017832) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 1117015865977405536) (lf 105015105872015) (lf 105015105872015)) (node (lf 1958091) (lf 9150449847353957941294) (lf 1958091) (lf 1958091)) (node (lf 139104127590573) (lf 9002803818478277361676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 1116971880478695440) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9298239956233342550032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 9298240000213807661152) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513076) (lf 9076689875064563744782) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12953313437) (lf 1135014318951071772) (lf 12953313437) (lf 12953313437)) (node (lf 4094074925) (lf 136351656640566) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 792718756635082774) (lf 6510321741) (lf 6510321741)) (node (lf 139104597410012) (lf 8781541999571487998020) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 7896107270340352737310) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3260777) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 95667175669776) (lf 62126769446929) (lf 62126769446929)) (node (lf 1646737) (lf 7822284277342989189172) (lf 1646737) (lf 1646737)) (node (lf 1958063) (lf 7231799294908138962958) (lf 1958063) (lf 1958063))) (node (node (lf 7822230220957683957892) (lf 12214362166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 94568603549726) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 972862740790706184) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 7305649325995941199894) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 783720897659125804) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 116561923440716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 972867689868099620) (lf 16980353181) (lf 16980353181)) (lf 8121098337))) (node (node (node (lf 13355901063) (lf 3277113) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577765) (lf 963882476215304259) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 7527082324569524437036) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 7969822176946659196936) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174817457) (lf 9150287701274697891856) (lf 16174817457) (lf 16174817457)) (node (lf 16309199059) (lf 8855355995265201438784) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 7231871352502177021966) (lf 16175177961) (lf 16175177961))) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058732695606) (lf 112161729380396) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526963769417) (lf 972862741059141644) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131065) (lf 6789194542823244169252) (lf 8121131065) (lf 8121131065))) (node (node (lf 99517413499013) (lf 1116987273641484332) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564831) (lf 136354475212896) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 828759096714264624) (lf 1892581) (lf 1892581)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p31978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d444ecef711b905263218055087d001e1a38105010e017402f806100b205240038f4f00ba017c02d8059203e3b6244dc8cd1139001e0a48347020a021c07e805f00c2016c02c8825000e3c4c78081e3043619ac3338661043a089479f8f3d1e723bd444d8f20904b06dc0ba802101f5001e02c834702921074003855908e605f422981b9098619a43e8400780b2131402d805f020a1b8c80f8825081e3c0c11f8f05000e3b2c816813302f6158478687751ea5209602c805b00be04143718825205a04cc0dc817b0ac2130c3e84f53810e03f402f805b0016002400086230c9240dc33b849d016e237478387ed0e02211444b81f3085a3bbc284805104fe05640df83009e9f3d9c7b081e3043619ac3338661043a08947bc8f771ee63d7c44d8f6a9db3131476c4ef79202211244dc7771099209604380fd00be016c02c841d203e12f426284c31e0636447658efd1e1214347a78f050e0611d480646e3a03e0ac62628efa82930d1c04380fd00ba017c030805b207a096c3718ef7098a130c76c8d8d1dd20ac40dd81d90452087411285ef1dca3b5c76e81491dc51b8e1a3903d04b603f4057805f00c2016c02c8f532016078c15a82b3104a3cf46cc85ef03b6134420f85af092a125c24c901109123ce437181ab026605ec015858f1136054c1ca8f208dc70f741ec86e2a0230bbc27b46e389ba12243648f391e7612743718be4a01737c48248f00904b018402d82b50566209479e4f53a07a0d1c07e8059097a3d4c2f7855908e6076c0bd8595031217648234f53898a12f41a3903d04b603f402f805b00b23d4c7818d9120163b2c099817b0abe16e42f681a103b5402e043805f00b6001c782847505d208d411f8b7d1dde3bf405b90109ea712f41a3903d04b6021c02c82e91da640b4099818b02f6113c2af8b7d01662d3c0d085b89da7096c02c8087044a08a4174866d098a107402d8f5308a62df42b080b71da53d4e12d8059044a0ab415884bd01fa136c7a9844f03b6062c0bd8139027616e40d383b29137017c030805b1e02021c2ad8f3f0eee213410e8ef4904b017c030805b1e02021c79b8229043a089479c8ef51e4205263c5884c800f143404380fd0016001c0008623085a226c3f788250292064405a81db0bce1e14805425b820a021c07e805d00be018402d8059207e096c7898e03209306dc26081d903a205d42e99047827616e212dc41d098a3bec336825b1e2a3b362ac847308a5096e2628d93097a107412d84530abe16e42f681db034217647668bd58a1a2f5212dc4c51b2612f426984db09ba113c0ed81d902f60fec09d8133204e16e4766825b04aa177c2ec850d0d922f7c24e8f18a08b04d41d9504380160024000847308ea3c5478b86230c9240dc3ba80b70cee23743f68845112e07cc2168ef10a1214342858ecd1e3604cc028833902b940ee3bb87830f163bb47758ee30e1240662ab876a909b191c31180090002406433b80b711c607cc3f9c7f31099403632f84530a7a15842af8f0d0b721de42f6900d093613da7bec18f01593d4e26d8423010e03f402f8061010a002c003800103ae064481d849104523d4c7ca850d029220943f7889b085a18bc7be503b8312021c02f805b00b212f426284c3089e11d40bf8139027616e40d390391dfa3b2c7818f051e1214347a7503985620ab41d94f4f8016000431186470f163d3a461c105010e03f402f805b00b2107425e84c51b263bec7878f151d9a19b428684530a7a15842af8f1d0b721de42f6900d0936127405a84f71e32230c37f8f169eab188c7a7c677200610b277bcee105663d82769c21d056a3d547a78f231da6404477b4f55a0723c948088ed49e9f40dc7a7903b1e55231647788c49187188c0058007000210b444b889b0fda1fbc46188250b0205243c58f549efb11d411a8f7ca0730acc10e82291df1404618d9010a04f131481c4837a04e20da820d02f076540fe7b384c51db540f636f83f10f9d40ee3c59018a073130c16350378eea1924802503585663b7a819c21b0cce19ac3e8503183c6086a817c13902e940b60998174a0572d940e08b4ca053095417482c6a04f24244675025898a380a811c6110e7d2d0e0e381cd1685408636f87cea03f078c336821aa03b1e1c37a501b9132203647b880ca033191c802501791de2092474c8f711d1402e00580010b0a402c21450159202225a809c8cf1177242445d48bf9036234242ec90710b91fd63fa88bea023002c00480010c5e10ac0fa900f913a2334425500d8016000421485812017225c48088c2a01321d447e882ea00f0e4c34687a8a00b002c0008623085619dc801c89712022372800c51f0a0d3ffe34a86c49ffb197434748f38c661cfc305868e8fef1fdc4794ffb83ca079c1d9482d911e206e483882c8ff31fe440d4ff983ee0f4c1424873911e241c439492f883e10842dc492b925e24ac0154ff789f215327fac6a304e53fce0c185cd032d3fc61e981f705193fbe18283569fdb18fc22048d79086224647f884e8ff71fec44847e98fd2235c2fe486791ea219a431c90910c5241648389049fd722347f4c909106d20fe46a883e9fcf0f4c1434fe58ff220ca7f1c1830166066464cc107105a241c40b4b399672326405a8b10967302cc05c8b389fc3060c2e183bb032d3f7e34e83b10b71) (ReplayFast.packedGroup 6 0x2b4114821d1dca213476b41a78016041402e806100b640fa005c00b00be018402d81a71e020abc2638f96855f0abc36783f90f9d0abe157805900b6018402f80fd0016069c4128f00855f002c02f806100b6069c08282af1f19069e005810500c2016c02c81e3034e3c4c15f8f3d056a199c114821b1e720d6c1b28f211e7e19243bb82ba857f002c082806100b6069c78982bf06b60d947908f3f06c61ddc1148f3886c7002c0d3806100b60afc1b28f3f0c9e084c15d42bf80160414030805b034e3c4c003808700b2113c1b182be889f069c0f1800b00b2113c10d86450575113e005810500c2016c0d38f13000e021c1b1cbb509a60ba45db80b716f10afe1148f3903c6086c33582251e7e1ddc79042bb80c2016c0828f1304523ce4003808701fa0024000821d044a3bd479086250cee237446f87ed0fde211443f81f306fe097c135840106021c0479d425b8c8e1b9c33c41a780b203f40d382b3098e0d8c41241a780b203f40058007020a021c0308e03098e0d8c41284c1036e0aec15f821302ea2ed481790410276136c0d383cf03a505ce3a685f50ced002e12d810500be016c02c84c51df6002c3b681730dc63c142278f030bde11cc2cc444f8eda1dd43c587811e1a3bf478586690e120d7c3b541738ab215847818f0d0ef21dd477e823f1e09002e02d805f04b613146c8808700b205cc3718f05097a130c7848647089e3c0c2f784730b2a14240058eff0a3214842dc400b801600047aa444f898a016c12d805f09863c2425e805902e61b8c7828d91020a3bec20e8007010e15b42278eff08d6114c5da8bdb0c1619a45e9838b0f4e16e409d9000889f191c082805f00b63bec043800b0002188c802884d0cee127405b8eef11ba3c1c13f87ed16fa2e0c44b84db085a15bc5c2417380b6017c12d84c51b22041477d8007010e03f42af84bd089e16e45da85ed02e607640e982ff0bba13da371c41d08ea197c22941a78b72069c1d944dd8a5e0572177cef710f90ade1eb83db04050ac647f88da84b719b420e808701fa016c02c825b098a0adc461901f06b60d94114821d097a0bbc22985590abe1ea45ed82b11e6a36945e985b885df130c02c8009000211cc235844f09a6137478f8f311e5e3cd47798f330f16192431286e30cee0c6c46e8ecf0fda04cc422817703e60bbc59cc25f0601230e109825b010e016481c42b780b2130c15b901f06c70d941b187d085df06fc17987a916722d6a15bc2130cda016420e82b708a611cc12d82ed1da604cc0bd42b784b61314003808700b601642ac8561089e0adc80f835b04521ea45ed82b11e963d143c58f2a856f113c109808717690ac61588f410eee3c8a158c7790eea3c9212dc66d083a001c082808701fa016c0428059098a364c12d8f1108d6114c25e855f0b7217b42568149176a0d6c0b9824f03a618d42ec843a84b7016c08284c51b2619b420e808700b2096c80f835b06ca3c74158904308a50ac625e80fd0ab2157c22781730b72230c2f681a103a5096e02d8087020a19b4262841d00b20ac422984d320863c741b2800700b205f45db825b016a06fc5a542b1810e001c227821317690ab6477887e800f0d1c0828087015e017402f806100b601640048001000e0ac41568ee11eda3d9c7b082b303c6086c2ff86090c8a19ac330821d044a3de47b98f5f1ed618943bb867711ba1fb442281f304be09ac79b8f74855b0d1c04380fd00ba017c02d8ed9015b107402e806100b601640f1866d203e0adc2358453097a1314261903f1b1a3ba41568229043a089417780ad1dca3b5c76e8f4f0b7214142a8802b1dc6014c371831b1d910ade81a8f6485630ac41a380fd00be018402d80591d963c04412810500be01841588ecb1f1a016c1a382af81fa016415741a7834e17b40eb42af9e020abc15b81b71be240bc805840d07653b4620d81e100aa00aa765c2b1000e0d1c082808701fa018402d8059001200040f18ecb043617fc30486450cd619847688f2d1e263cfc79c821d044a3bd479086250eee19dc46e87ed108a07cc12f826b1e763cde25787010d8d3b4602c88249d970ac4003810501fa018402d8ecb1e5a3c4c15a8ed108fa17bc80884ab09a13b4602d80611e6e3cf420d81e300b2134424c8229044a3ce47909037207a00ac0998ed0a06f021c030805b00aa014c77a90371da140f6043806100b608a410e8f391dea40de18d86e29d970ac41a3810501fa018402c81b705660aec15f8e0302ea40bc260813b076616e40d385ed03a51b8e00480010c8e1e2c3128eca8563001c082808700be016c02c82b1068e407c37184c51dfe364423584bd17a616e42af813b02f52f4e07e84ad1e9e2f4c17b80b716f90ac60038105010e017c02d903701fa02bc26282b11dfe3644235896905de0ba47a78bd916fa02cc05b8b4f17a612bc78386a304d62f7477783dd0c86015410181ab06721f1a81bc34700b219b40038105010e016c2629037207312f433682e905da03f420e903d02fa05ec229818b027204ec26d81db0b72069c81c503d8abe113c5be80b3016e2d3c5e981890bba16e281bc41d015e3c446c9846b08a612f42af85b9095a2f4c0a480b5016e2d3c5be81a704aa0a12411c901104523ae47f88eaa01b12f42af85b89ea736842dc4f4f8bda12b427b4ecb8cee)) (q (ReplayFast.packedGroup 6 0x19d2859cf3b100d0abe36f82aea1633b3c048500180fe4002857c84f11fe42b63fe808a8a3b14742dc50ab8206022a7bac0691ee9239e48088e6a15312542dc48f781d6203e47f880e91db23dc47646ab84d2189c24e86aa91df018409788ee90d721ac17148ef86a6151c477906ca12b077c84a48f18da2216444588f0a0d318d483450a780920282834c52920d122064848881073d4296301868e9ef33de4832c1df20c9428e0688158a133150c84c50a18c621a5437b86c6a133105432c9099213f0d2c836509d808a028229dd00501d514de29b85ad0a75423e036908ea1370f3414244418836110284cd04d0895425e224889781d62044452411f912e2404036811ea12b0834172886b90d6213a83fc043104f046c050474d91fe209a2fac34b041d0d3e20d804f20fd09e62fb85f50be2151c817834f115209e43a65093871a0742848c55b06be05e2847d05d209a195e0ef86568d571a44355508d833a0352845c12f02d9422619783b2a003197c20e84792001140628085b8a10f1834307802aa10b10541a9902f20da413682688a8a10701840485081883a18c4027846f20ff12e421f5055a0aa3bea15ac41d0cba11e415a507d8ca2112283dc061089141e63a7861a9e03018482e437f88060dfa47cc5f11d9109e646688f8823f228c77d40a98096047c0ce80a904f2034a32bc6571e01025634a86c68127024c0008094a0ef100c1c050758a7a0d1c0bd5069883641a2839c6591d9141c640d88389d9f3b3c44b506f806a40fa834c05320d141b60ef8659041d41ae20182e4a0d3120c220506780623b22832c2930419418e20a81df0cb2083c22583470a7a1daa830c8a9209a083282fc19d00961fb282ec4150caa15042254447882a150c223505b8f0a19da82cc00f003e18fc2938440a0af40f40485055914223fc3fe8090a0a714a40ac5051a02a228a827c33702b941364668856a0973ce444a45558aaa16e2824c677208f1124821cadb11b5410614a820ca07f104c315850b085940f6403888b1156112281dc415088d2ed620e8471176940e6384863f0c3540de286842c97a718fc2938bd29fdb106c7f65035881e07425ebc54317ad40be32a8547089540867b2806120232384402c09106df2334402436d86da0ea41b7487d83ba21f2805c17b02f2004c07880a0a00b214c408c8f7102140062ac84529f2f004c00781749f1b077c1068f799dda02427bbc7090f221daa7bac1df025e0d2c10788ef82da2154414c8ef10510d163ab875902f10d061a283a306813dce36b87c89edb0ff48104f6b88fe18d43474747877a0edc1dc8c8482fb0fe43e6417982fa006c0bc40098eb200223a0c13302ad1b363a386030e811b2636686010d913d9e1d087ce90bf23d442f4d078e321c6c6834f658c9619da7b0c253054d3d7e32182029eab1c2439f4f4b8e1218fc39f4f4587ee0d9a7a0c61900553cfe3c38f409e7b02dc61b4f3b9116238a196c32d02ad3ce647f88a1089107ce0ee803904d607ca79bc13302b93cce05380fa9e63029c06b4f2b9ff60ecc38783129e3b1c243a14f0d83c6086e335821a90f323f443c4f0b850e0a3c12b80d49e13063c0c480d489ff13fc38943298652055a783c1e504ae00aa781c4491882024a764c0611d913c061a6820e9dff007430d4efb8cb2112620a84489deb0c241d94ef3874e0ec41424eef83c6199c30d4eed91221ff2774c13b0aaa141a771c06f10493b6611b82849da7023c422c8451d9f24043ff486f91ee21ba766c675041a3b2e44888da90d723fc4354ec9882a11246d2c08f1883228447f87fc916f23f445b4bd3883612145dac04908812d2e241868e8857104c2154adb91fe228246fc1dd03e5230e03880a090ff2bac571816915b51c2e38585b890fb0c6c312803d03e9213631184630ced209612a80ab01f51fbe39c87c28fdb04cc0ac40dd87fe1f3a06cc0d9002203723b4c7690f991fae1fa82ba8b431cd4392861a89530fd43e6866307a217443e2869502c1128e25185a109511e9e1fa87ce8a9b15343bcc7f510751dde3e98bfe8cd31f4c620464f97fa30043ed8bca8ac3176c3e2444f892e1b6c3e783ab0d3905863e187c50e1218e430d415b82b6004c0b0436380a610f215fc00d0fda1faa15dc74f0f990abe1fe87d0844b18d421d40ad8dd2191c33c40878c4a07ca005c41d1d99001e02e806100b6002c0568ee1000e131c7bb400780160174056806100be3d840828f6704523dcc00382250f0e3daa003c00b00ba02b4030805f1ec204147b382291ee6191c003400987f21f2a003c00b00ba02b4030805f1ec204147b3805b1dc20acc1148f73000e021c07e8009000208741128f5f1ed6189433b88dd11be1fb43f7884510fe07cc1bf825f04d6100418087011ee9069e2958596815b002c02e805f00b63b64056800b00ba016c26284c31dd102b6336800b00ba016c02c81a70452089405684c51dca0aec76e40ad834e02b4112821d0452002c003808701fa017402d8009000213147728ed71dba191c312867711ba237c3f687ef108a21fc0f9837f04be09ac20083010e023b9a056c1a70016017402d82b3015a084c15742bb883a1e2c3bb8ee31dda11cc15ac55708a50abe3b6866d04520894772903b1db902b60d382b30426069c0058105010e03f4057805d00b6) (ReplayFast.packedGroup 6 0xf431681f51086224487b82411fb143de85385f500e23dea854c1131e9a01940928f5d1fae09047ec845d0c9a3f5411e82331f6e3e2c43e88431122083414f822789863f6a092c2271faa01d487b8fd708f6049484e4227824a044c7a6806721ee3f5c02282271f32446484e823d00e209041198fb71ef63f647c588b30c4a214477b90a908b23f2c7f685291fba10f418e84b103ea00e476350a9869642a288cd0f71fae12147e5848f1fb2044c7a680670c96115422488a31156216477b8623047a08cc7db910920da3e2c1bb804103e943de02281131e9a43dc7bd8071026644647ea8067024a028422a8241044e08f41198fd91f323edc7c5878b0c4a0ac288cc071024a446287bc045024a43dc7ea8075223311dc05050f7844e08f45dcc56d02c611142b485431f323edc1b6834b1771044e1208fd902263f2c87b8459224543de1198f8b04823f6411e8fb7044e3e6489880451eba21f442190f52245044e1208fd92266089c7cc811308aa12142388fd71faa43dc88c41138092044c03780a0a02f405c42451338c9a4482898c11300de028412082271fb23e64326848b1fae446446d912fa1ea44b623b8fd4a2573bdc46e91298f0e19da893c069069643ba892c4550141448e2628fd4a243089c7cc511f8dce3f6a88ed04f1eb9446e25884f6a23308f41198fb71f161e2c3128676a22f133c7ed50f391be10ac12f90f2a1af010421681f50a12435a88ac05f2175426632c806d052a4262214c03f0851444e16085258cce40c228ec5250a394446284910f862a056a85cc06b2171443638f861a8da30fbc20845f38be61b4244bc06720fa0a5c44b46d1852e1b42885c52f0885442632586232091406e31380a3007609a405f901b0855441e32690e6a20b179c0ea416b869605aa214c50d0851440e1fc83b2a203179c0e94583a0ba15042c150ff8ba21efa2c1c8a7118a160a87ec3370a6143ee2a18aeaa1f306740ad50f791b643d656d8efaa1e7126c06b50a98f0e083a0d2c0d7034a42a2878c695119543be311878b041d43b6315842c91db2d0c42985f311d943ae3118b42842319641498210a1d3012431a843ea1cf0a4c80250e58a760822871cb2902d22cda86dc50d21b543862f8842a8cf719ec2f886789fdb14bc7f650df9bba16e286ec00d1129436e8668623007e237480a842ca16f019485b50cf8c9a0832866c6230ce9413677d904d20d942f62019094a13f1eac38487a8a13340bc77d50858c7610fa831c6830f261e64389861aa0c30a7c802c0eb200a083281ccefb0cb240ce149902f915640ae42c820c842314ec10848f18d2223c2476c8ed0da140863368452a017197c2294ff580da418a09dc92f02753f8e03b900a9f1b017c7c64ecd88c240825a5c3c51fc5213e025884e9687193476649098ca24182483c45f17ad09e60358278920301b484c48ff83c640ca47ec3c71fe923d620d90cc91b3117485e48d580b642da355c6e50d55233602f90649197106c81c48c980da4212463c415205d22ce036909e865304d4194432d826a0cb2043c1dd010d12a625487a6915f18d45a54893968640aa0cbc183032d06be0c281ae836706140d947b78f5a1eda0f8c1dd03e107be0ee81ee83eb07740fa4199830606620cdc183033506560c181948853104c214442f882610ba0dac185036906c60c281b08423077c108420983be0822225c415089508360ef820c8417077c105444d882a1132445c46311a921ee449887a9083224c4204835912620d2403c88b100d1fc646687f0915323344544813919a204a456c8f51165206647a88188fcf23f43f3487591fa21d2442c90711092076483881c9113241c45748879212221a098c909026121de484887690172404405449391fe124a006c8ff001917f646c85fc8b57232c2d54887918e16aa442c8c90b55124e4568492873f22241cf4883910a0e7a40fc887073d2076441839e8263207409847e7903e04c2006c7e700191fc63f8800ca0fb019c83e506d80da41b2780c45f1e013d7e0f08f5e83e718a40f94ee988423ba277dc06d1df50d8e20d8362856f078415b422588360892005c07f001509760f2825c835706240d5420383c2080a21ec41b0879110e20d844288a71074229431383ce0c4a283c4210a0d06ee0c581ba887f106c21f443b883610ea3b4c3f90ed1407e040901e8293106c0a450cd896210fa827c463219d083e32681df219a083a147c133209d0a2614483a5051d40de2319036a1b3028c07548d5807e40da427c19d02ae008406942b18c96213c1588f64869f18ec1a7483390660e7c46a8888a1af0c540ae48a1836e03ea42cc88b10b1213e0ef8415109e228410790750895238e42c888b11c61bcc3394ecd83be0a543748ecca1ab1bcc33a50d38cc6434634a861aa19f00fc4269003206d43367658676a197411c33a48b5920e22d281bc4130c4640da864c0350121431e0f1824a905b20b420250b9882a42e2862c66b06ba3dda09dc70b0b7204ec28341738c9205ca861c50f085b104c21650c18dce19d285fc1df041d17d60ef864d0be941860ef907d053e41821b2c0ff011d086e03e81e306ca086a47dc64b089105ce47188fb02e542f631087811ec942ee0188090a173150c225504183be410285bc64d20c942d631186470dd219d279dc8071e76))) (q (q (ReplayFast.packedGroup 6 0x238e11784cb87f60c7a242c49b089241442154227863e089c1fdc7871fb1089e11384ca863f0fec7cc831f044f196432982271fa90c7e242831e8abf00e413288de890b00042428f8b0c5a18bc4714485890a08ec7ec431f890a3f641fd8f99214e3dec2fa88511dee157c2428fd9000243dc7e58bd320d23f747ae831f215143de0898fad0002010401f81f511be3d7418a831d04ca3f74763852b21f1429e2428fd902263eb41fd8f99000240047ea806d214e3d3483288511dee43dc7e5823b1f1600fc0208f5d03ea01140998315063a05742958fdc807f00fc18d81f4a1ef12147ec800117a641a47ee8f5d04760c7c7c590a9807a07d2853c4851fb200048008fd5091e0fec7cc81111fc701b403881131f5a0284016804700863e2c763826511be210c4488adb20da0d1c7f1887f8a7a11322fac069069642fa242c1131f5a0fec7cc80010c9a12147ea847b0bea412433988db112242dc43f8f4d00d2133c7bd8fdb0ab20a5410583471fc5412600086230c42238e7e58bd31fb921fe32690b7041a3d3414a9116890b0fec7cc864d02263eb4000806d10fe3f2c5e984851fba188409388e321ed21fe1fd8f9900da1934311845920910fee000848b04423e2c1fd831b1eba01cc43f43fb845e3f641fd807320eb049c05043fb8092011c7e58f8b0c46044c7d68041105207d47ea8ef70bea23741fd867290ff049c84e4829808211640fa889d1ec9157e11d8f8a890f3bdc46e8674856313f42dc4001824e0002147c0410c5e2ed418d8063913e1fcc0fa40019fae044c7d6855f1faa20a47c58001005a012402280431f963d7476384570a1a0994571400180c601c48928fd700c6157c7ea882900023f647c58071056218bc14742b180023f647c58487056221fc7e5813300823d745da889f0fe607d418d90a8890f00047ec8f8b062a121a821c06d0cb241025dac50d0859121e03880a1045e121c7cc8fcb008207d487a884290ff01c443f8851114608bc7cc806d0cb241b483a844a90ff01c480a887f051f0a3c7e5487f808210b4284850d02ba3d72158c071051f121c05040019f16192c22e862505620a3c7db878b0cee237446d90151dee2b6c43e8f5d0266435c7e58001062a0c740ae852f1fb900060fa800108910ac60898fad005a012402280431f963d74763850d04ca40ca147c62508ba192c03881131f5a02841158f9900da0ac43c08fdd051e12047e5428f90fe1424286828f1eb921fe0208625206610b444a90151122237410682d10ce90ac6036845d0c9601c424082b11f9604cc88e48298abe3f540318fd704763f6441482371f6d20a641482211f3120a6023878b08ba01c403688291eba04cc05082b10902188c7e54829808e192c3c58071209e3f2c24080a08abf018c0388fd702263eb4414802d0092011c02280431f963e2c7ae8ec7051214341328bb520663f64805855f04ca18bc7268ae311be21fc423884b1e9a21bc44d84bd0986040421785b91fb62c3424d82970b9e0b8c37084f6a067118c5714bb588aa2b8a414c06308ee230a2fac6e9044d0fee323822686db06740e9406380c63f5423b80631faa01d41b684711d8d018e7bd83fb1e9a018c1b68ec71fae150c2fa8bb51f3208bc7ec822b0442192c22e8fb71f16112c3c5862510512ed62a180630086044c7d682930cb22ed47ec90330a86112c22b900f9f962ee631a88f4976b196422e902f089517d67bd85431e9a018c0898fad08aa12347ec864b089622ac42c85f520ca3e622fac4551ef6150c7a68063091a3f64325844b115223842408fcb045621343c58fb6899708bc7cc43fb86da3b1c7bd8fd707f63e2c26584550bea3e64115822f1f6e3f643c5862508ee3f5403585430c96112c414d0431ec917d622a912d00d208141fd8f8b02263eb45dc82431fb218945a18501898e3f6a265c36d1d8e01bc238c04301410fee053806f1c9a08dc110823b1f6e3e647ec80690c9a17d41a5878b10aa224441488db109a3f2c3218ed1025a05b42a18fd508e22ed426581490baa14021b6cf7b1fae0fec7a6836d00de403c8538fcaa01f01bc05781131f5a21fc88c82651f1608dc110823b201e3eda88cc11301422df40238288a01f3e648938fd895c718bc46f900f085921fe22b912286db11547bd8fd702263eb41b68477091a12047ea85691fb23f2c03585430c9600ec311844b114622a480a88e1085a10ac33a8677016a0b7c2be8b55179207345fa436d88aa3dec0898fad10fe3e641b68fb7046e090c7c58fd900720994043912f10850db61b9834b06da2b8a43fc0af02263eb4110911887f70fec0898fad02023dec7eb84771faa15a487d43fb82263eb408080df015e3f5c1fd887f0ad201d4050804722333e2c144826515b921fe7bd8ae715d621fc2a185791faa2bc403a902107160db21fdc1131f5a0fec0dd50a984863eda1fdc3a107560fec1f9828b15be2b941668adc8227044c890423d8c9a3bdc46e905a8253097c13e8125810e3e2a089c23d1f6e044c0928f5d048208cc7ec8f8b0c9a21f4312912a8227044c7a68065024a3d74854823d1f6e04a47e5803f04663e2c317831b03ea210c44882411fb219342fa8459041a3dec7ea829f001619947ed4129825208cc7c54129824a3d7422a8129215208f47db8bd31fba0c7c0898f4d00ca) (ReplayFast.packedGroup 6 0x12b4290843b06c618fc7ae83211fb917ce08c8fd91fb6020403d85f29fc7000474d81191fb211847ea84551fb6408426285f39f32405c7a645518aa216e223dc0011d3603fc23d40a782323f640008e9b014e1154230846908ce3f547eb8fcb009e12c47a78149087a18742ff863f1f161424294800b1fba00cc7ae8f7b064204bc0a5c14b03e9029e0008e9b014e016c82840a782323f640538f8b0c4a3f8c7ed864700023a6c2f9809091d7126c21545f386de238486040a79fc6000474d80a71e9a016c04880a71e9a3f6c08c8fd90c8e1ff41b7904111d623847d686e90be619d2828cf4d014f029c891504180023a6c02d81191fb23f6c3fe8891043a3e6480bc29f219d3f8e0538fd500023a6c01980351f163f2c3218f4f88d63d3a59cc8e106de024a0a3c33302ad029e7ed81191fb2191c0008e9b00c2029c07e84491d9222a401688e1028d029e0008e9b00c23f6c08c8fd90c8e029c0278fcb0c46432c08c911f1fb1029e0008e9b00c23f6c0538f4d20fa22ac454880711c202440a3c1191fb2000474d8033006a00c47c58fcb1eba190c2588f4f088611f42978fd711b23f72053c0a700023a6c0a3803500623f2c7ae84b12119051e0008e9b00c23f6c08c8fd90c8e415a08cc0011d3604647d68147167203f40828ec7098a029c7ea806102263dd47e5901709123f5c8208fe321763d74269908ca083000474d80350226013402590411f163d743178bb4a02f000474d81191f5a2ce40828ec71eea3f2c01a8147098a3f540899017009a012c7c58f5d0c5e41045da842d1fae142428785ef1fba1e642cd504180023a6c01a811300c242c280bc0011d3604647d68b39020a3b1c7ba8fcb006a051c2628fd5022601847f180909e733ce44214fe380023a6c08c8fad167204147638f751f9600d40a384c51faa044c03080a701fa3f6c3ff87fd202a3bdc44885551f32088c7c5862f21e53dd631a847f1e9d2ce608c8fad1fb6000474d8b391faa01847ba811308be116c7638fd71f9600bc8348f5d1fc61ffc3fe8ef7112215547cc82231f1609940f7831b11ed3f8e0008e9b1d8e00bc0454f759fb62ce47ea81191f5a3dd484c8f989eeb3f6c59c8fd50ca2000474d82231f1600cc7644f4f809e23d2774c0351d912ce6262814691ef08b47db45558ca641020a3c1191f5a3f6c0008e9b1e9a051c7db8555112220841168f988aab051c7db855500023a6c08c8fad0206016c85648a18242213a2aac0011d3600cc11c8f8a828f000474d81191f5a040c7ed81471d8e15540168003006600d47c58fcb0c6e22843fe809308aa23d2450c0011d36040c14b805b11ed208632988cc8beb0c7480b455582323eb47ed829700023a6c081805b0276200443786eb20d5051e0008e9b02323eb40818fdb052e016c01780a3063e04ee000808b1d3504667ed80011d363dd459c8ec7046a08fc1148f8b1f6e3e643298fe302323d3405180ff20c10466891845500023a6c0178f751c9a117c22d8fd71f961c0c08c863520d23d7418d814701161ffc3fe8ef7112207d42fa862d1ef63f742938225095a12ac2aa813a828f0c6c7268f4f098216e428c84410022003c0a38891041a17d414888a11ef5051e72685b900023a6c0178821108607bc0fa80b30c5a051c7ee812f0e163ba47bd4fe39fb608a47cc865300023a6c59c8ec7005e3dd42808f4d098a3f8a824c62f08551406329802f01fe140280bc62d03e9403e328900b88b611227f1d0571fa90bbe177837c9eeb000474d805f04523e620a5d01702952f4e2868ae296733f6c1148f990ca6000474d805f046a3e2c019823f1f6e1c0c0918b39041a0a7c7a684c51faa044c82a4bb9a1ea1ff259cc0011d3600cc42888571dee0dbc048845502263f5459c8fd708ca3f2c0278bb88227000474d811308b6013c7e54b3980023a6c0198e4d0bde13dc25e84b5096216e47e585510c5e402c46f803f0032003c12f8f5d033a034a471cb3903dd140614f808f1dda0832265c4651fad123e454844888f713147a6431f91ee1ff2113d0c31fb9044e0008e9b08aa116c807403d8bce076a000c001063e00f47ea807508f641fa01ec2271f6e00f43258112807b089c7db803d0227090c7ec403d863e010c00082271f6e044c7d6848f003201cc0378f991e9a42dc4288ef70916047411b8f8b099611647e584b1087a035c294825f1eba00f404344cb82263eb4824848f00e63e640378f4d216e224446d90d4891f0c7c02188270916000218fc2271f6e08ac7cc81131f5a0c7c7bd806904863f6432682371f163b1c01c8265010e210c44890651e9a083414a8500863f3b1c1138fb702263eb411b824304563e2c7ec8f990c4a19342af8843112242dc7a68001091604547f19122844f238c7cc80010996123c113831f0eda2f4c02c807500e23f547bd85f510ae22a4226853d0bde16625e9c1131f5a238c7cc80010996123c113831f0eda2f4c26a84e309c243a484e8fcb1eba1dfc11d8fdd1f1618cc317868f007e197c32d88431faa3f6c448806d20812f4e0898fad11c63e6400084cb091e089c18f876d1c9a2f4c7a6806520ca215c45485990b3614f42268fd5200212f47bd851d1eea3d725e9c1131f5a238c7cc80010996123c113831f0eda13142638fd51fb601b414a820d10ae22a4226853d0b31)) (q (ReplayFast.packedGroup 6 0x3a6c0188f4d00b608c40948fd90276022c04880ff08d2119c76381939fae3f2c2f7852a8277030c7cc81291fb219342238fad1eba08c40008e9b023e3edc0188f4d00b6029c3678e4b1c9e1ffc3fe836f10163bdc44888e110fa433c85f8f8b05220a6414e83490602097c13e8ec7014603fc05d8193103e1fdc12d8fd508c23b3480e86748253111c7d68f5d0462000474d80311e9a044c3ff87fd1dee2244094829108f5044e0008e9b00b6029c09d809101fe3b1c089852088f7030c7cc80011d363d3402d80a705ca0832223cf5d00023a6c0618f9900623d3402d80a70206022c3fe889120ca0b9632c85208463029c37e86fb1f5a111c7ec4129860208d412f88df1f15047e0008e9b1eba00c41728fd9088e3eb40618f99023e3f5c23491150ffe3bdc7a6805b0ffa22448678291014e1bf4207812b060208c412f8124823f0b947ec84471f5a000474d803101863e647a6805b014e11ec07e80ff1d8e103c2f786fd0a563f2c2338623023e11cc7ea8efb114622ac77b88590252433c1488300823f029c27b84c309363f5408f842a8a5711f488d447b85ca3f640618f990c9a000474d908d20ce11ea265c62504623e2a223c0c31f32000474d80311e9a016c08190af216d0b960008e9b00623d3402d82e50116040c11f8fac85cb030c7cc80011d3608e47c580a70cb600c47a6805b0ffe1ff440090151dee2244437823f1f5a040c1499065023208242f886591fba0d1c2af81f51faa18cc3cd8ec7062a0b947eb844708aa1bec34742e5814e196c23c868f0dc20b942008394888f000474d8031176a3d3c7e5437f9df63f52061cfe31fb2030c47b41198c5a0c8483f40c39fc63f647ed80011d363d3408c8fad0206029c333805b0a563e2c019813b0ffe405477b85f51fba030c7bd844720ee3f2c18a831b0c5e3d742af84cb21f23b1a061c07d1fc63f640008e9b02323eb42958f8b00663d3402d810302761ffc77b85f51fba18cc80a8fdb014e199c0f19077062a0c6c7ae813306fe1a3c22a80c31d8e157c317847f1f95030e061804b1f9618bc86b437f8a563e2c7a680a70cce04647d68fdb1fc63f6483b831b1eba0c5403e80011d3600cc02d81030276200c156880110de1db4201837f068e40c414882e104be09944508ec68a573f8c1118fd8888f000474d86350206016c0199077063604ec18e8f5d0ffa3f74834852f00a62b6c7eb844108aa11bc2238fd48997000474d80350a1214ac265842c8187012c20d852f0056110c061815ea0ef000474d80330206016c04587ff1dee17d47ee863310060ab43fe8adb03ea17c43178fcb0a321a3c3b690768a33000474d805b0a31429e40182ad06f9146623784550a31089e113803f1f1542767648fd4a1331bcc33d42278c3a190c32082271f9542360008e9b08c211ea83fc1f520d7212c1b7808a9fc7029c7f18520a07b013c21e501782063b22774c1031dd13f8e0008e9b08c2192c7a6805b02323eb4081903d20c13f6e0008e9b1e9a04647d6810300b61b847f1901704b63f5423086e71f16087c7db906b1fae3f6c830506b80023a6c02d86e71f160154321906b08fa1102835c0011d36149c2948fdd1eba18843c180311d99418600080931d354146312855ea083190c02a8442a02f1b840008e9b1f96119c01a808f06de2384866864b08f53f8e05386fb1fb13f6e3c5836f11c219ea373c64b08c200cc33cc625097917ce12e83b2843b1a6c12e4119823208a47ec4119814e3d340008e9b023208742a8c4610a43130c7ea421d80023a6c02d821d1f1600cc048411980023a6c7a6805b023211ee7ea825b8986029a08cc7fd15b6000474d846111f5029e08c8fd91fb611ec12d8f8b0c4a191c860847b014e3b1c0008e9b11c20dbc00380011d36029c763847b11c20dbc1b28f4d0a42236a255c6250c8e1ba4243855e86cb00bc02d836484b73f6c08c8fd90dce12ac7eb825b06de23842a844ab80023a6c7ed84ab1f32017c23d80a71d8e14047f18f4c8957096c3fe8adb08f63f6c2f986791fc612ac7a6907d1fa919e612d836f11c211ec7ed81191fb2191c33c878b043e3eda7f1c25b0a421ff22f9c25b06de238423d81191fb2000474d80611faa087c7db878b095619ea12dc47b014e3b1c0008e9b04b6001e00380928a3f1564236902084b711ec0008e9b014e3b1c01781191fb23f6c04780ff1e9a1b9c29088db0aa2096c3c28fd6895b149c22044ab82323f647ed86e91f5a12b47e5846b095512b61b788e11fb604647ec86470be62132255c1191fb23f6c3748fad06de238423d86470c86052402a84ad0956110428f86770be71e2c1188fb68a3f04647ec8e4d0c423f7428f85b88aa311ec7ed81191fb2191c33a90cd0c3a18847e58fdd08fa14ee29380550881148656d847b1fb604647ec8647098a14662248fd4897b3cec047447b82323f6423d8f7b0a323e2c31284bc8a33000474d845502323f642348fd708ce3f2c72686430292015425584ad088214642dc447b814e3b1c08c8fd900023a6c2308fd508d23f5c23d8fdb001619b42628f991e9a017c14f80a30a76405a25ec0a71d8e04647ec80011d3611847ea847b005e017404580011d3604647ec84671f9611a47eb84611faa11540538ec7005e39343ff87fd1dee22440fa85f31fc6148425e85508a43) (ReplayFast.packedGroup 6 0x220442d826e8c570a9c2fbc83f10d1161622284d08aa3094c16882728a7f0214125453b87ba1f12295c72d0f8513760f4824888db17441ed83f90f8a1f343e786b109b90bae1ed846c81e7095417580f30dbe0ff4163452187b617443e141b587d617940b4874b036a0d5c28cc879107511b62e8846c89bb198c0b044cb906a22e2256c1f7067911b635c87c4888f1c2c3a1443d8b4a12921fdc51b0b710dfe1828880865b0cb4250419b877e171405c814503350cb645688308657014c842432984260b0a183c0b701ca0b3c177c1b305cb041c15cc81910790a7602f845f0cb20244620844a84b718bc2af423d8bea0c74177423180b642aa113c03f108a024a0d4c04b02be06240d485b8814f196410640018002131c05341b98abe04147694193843a0eca0c8c079222505ae01981051da64142003c007012105361538867103d04b601a90b1207d04a601890bb1d9e40da092c50f21d9044e07e8ec881870c540fa40bd8c9a1e2c42640638c221d0a000c12900023a6c7a6805b017a3f2c01a8063011e1ff456d80c31f32029c261837e815310b488881f480c73d340008e9b02063eb403184090f99018e7a680011d3603fc763811302063eb4054819d009603f472681d1035a018c7db8329024a1d040dc9088824b3d340008e9b01fa044c07f8ec7033a07440d680631f6e029c0818fad0dfa04a405e8fcb006a016c0dd82b901220c0411f87ff04be09f47ec8ef70249018e7a680011d3605342f380631fae044c07f8ec7033a012c09480bd1f9600d40618f9900b61e2404887fd10061d3446285850a12056482f812d02d63dea0a6c0631fae000474d8f4d02063eb407f8ec7022602a40ce804b01fa04a405e8fcb006a016c72680910ffe405481f8fdd03b61034204832d0765018e7a680011d3603fc763811302063eb4054819d009603f409480bd1f9600d472685ef03a6076c1f9840d076604d4196815902ae3f742848315065618ac21680631f1504a605e8fcb014e000474d845b0a410346051820901ce059415f40bd8226030c7cc80011d363d3402d8e4b1c9e02f476380d11fae41a42948fd902523e2c019813b029a023c22a84b106c5053605380011d3603f40818fad0bde1bf4295413b8c4a00cc326805b0ffe1ff477b8891010e07d446a90cf217e0c141df8299053a220442d82728253044c0688fd70a5202f476384b12081034605e8ec701a23dd47ec40d1817a3b1c08980c31f32000474d8f4d08d2034409480fd02063eb40ce84b101b2097c13e8f8b006608f4043412982524182068c0bd1d8e044c029861d0c4a18847c58fdd067214bc101844301a2056a094c0c31f32000474d8f4d00b61ff41b7889111c204ec7ec864d08d2235409490bf1f5a132c0a68fb6827702f47ba8ec682530dbc47080c31f32000474d864d08d2416a05ec11300a6030c7cc8f4d00023a6c0948fd90c9a04ec7f68fdd0c4202f47eb84690f020d948598676817b04a47ec811300a604ec7f68fdd0c42000474d8f4d01fe028c017805b014e14a4220843d0c86126c7c580bd0ffe154404740bd80023a6c017880b1dee02f40fa8191221d04ee0618f9900023a6c7a6845506ca1ff456d813b1fae11b41bf413b81863e640008e9b02523f643268f4d08aa0d943fe889100b642fc1b788e1029a04ec7db414d81863e64326811300a60d2c3c58f7b0cee04cc31286211f163f7419c84dc8277030c7cc80011d363d340948fd90c9a0d943fe8891119a3eb41b788e10996416a094cf4d00023a6c07f802f0226030c7cc805b20d23f5c12d8fd50cb2117c0948da50a3104a608990691fae000474d825b1faa117c0618f990cb2105431a8f4d01fe028c0178053027e077c02d8e4b1c9e10fc24d83650ffe1ff440582bf11222b6c05f80bd041a41b485c844b078a0a6414e83070a7e1f9c441411381863e6405382e50225047e01884651769044e0618f9900023a6c7ae80311e9a016c08980fd01161ff4448906502563eb2089c13b02523d740008e9b023e3edc0188f4d00b608c42238fad044e03fc763814d0122044c7ec846708d2064a113c4471f5a3d74118813b025210040008e9b023e3edc0618f9900623d3402d808b10060ab41138f8b07f63f2c25682351fb112b60008e9b00621934233825b21390fee32180551ebe0c5411a83811fb21e0c3c58fdd1fae11f4256422790060ab43ff8ef700023a6c01880a7063621f40fa83811fb218bc3b6865b1ed63f2a0a6c7ff1dee000474d8031029a3e2c18d887d03ea3f643178f751f9505363ff882300023a6c018804d044e3f2c32184b11ebe03642218315032214240a642278ffe3bdc80a80011d3600c41fd861d0c6e089c2338fd887f7013440182ad0802080c18a823507f60e0209dc129088e0bcc7d64129825217dc2f88f5d00023a6c08f8fb701863e6401881df1e9a016c11884471f5a04ec0488f8d0ffe1ff4401829110163bdc44888c5060242fc12f847b1f1608d413e81f71fb23b1c31180a301fe3f2c05f80bb057e126c0a0814302922c74592847d06f23f5c3f2858488f70c6c0f7413b888e3eb47ae82310252000474d811f1f6e00c47a6813b1fb2044c3ff87fd046a3bdc4488f8b08f60c6c14888e28277115430e80011d36188c312862108d23f2c7c58fdd0a763f5a094cf5d0002)))) (q (q (q (ReplayFast.packedGroup 6 0x17a40518101119e02fc404880d098622646ae842f2082003427d88870d26124a79dc3a707620a2c11089e1097a347c30f8269005a40746ad81e903ba014c0f984c31aba105482084c71a9a028c0808f3aa083019c80dc4c71a993cee6a783a7075e210c423800d101a02ec0a1814117022ddc29383429a3f06240c58127115f17bc0e9461f805a352c0248047008a35ec4d78d710c3e3604457865b1ada35ec2d885b5091a1bec2618d7d0f3235fc29986f108ae143468f48af9ada35c46bd83a70b620ebc2da8d87068614e482047998c661e64347461f8c4e1bbc0438ef711ba130c6be84590c9619d225ec9e10c3e12f43f4c4c31af912f630f89e1044200b41d383b1051616c42638d6b020612f46c0865b0fd2116c22f8d7b1afe015437d88af135e1e643e390671b0d1fa60168103097a3604030808f0ffe1ff477b88910fd2088c6b9865920c91fa66b88629135e237c6b8461f93c208840168105203642343f484bd098e367225ec0610dde187c230864b09791fa60308105005a3cec3f48e2300aa3784835d06b03e51fa6082845b0fd13cee377861f08c2192c79d8364a11b00b42618e2f211a1ffc26382311b31423630f85b7031a16c42da818f202a3bdc0f990df1da2387c24e8467085542267768364a10b212c1b78006a0ff131c6cc507780c2022a833c6f10f6a329a830c65b075a1bec7b5905f8f1a1f3280dd01b13c136ee38e81451b75406e13483a707620a2c37d86f1170d1fa624e901a8e0f1c1c3f450418a1e0c84640502d9dee21b280ed01d00aa01246a9501d9ab6011c6ed50119b8a38447f6c35b1f2d3f8e859808e93fb063c0c589fc9fbb0a5c08082e29fb716dc2d885b50462022c7a98061098a38ca7dbc49d16fd3eb61348b7e94e742cc00349ef875a0ebc22a846108d2387c710901f204219b4005855706d5088611089e1875a1f3a4d7c9af1f5a360a4d7c26504d2378a498c931052e0a4c6fc49318b6e16c42da8d91052a3d4a110c3a707620a2c2db818d0b62063c1108e091aea24c46ea826b135e12ec20d802b03c637ac26181f31c06210c32c806d112208340c589c1098e13646c980e5122d26be6ea826b031a063c7ed849d1c02106c01581e30c0e10fc240847f049124c66ba8e09074e0ec414585b7031a06242d8818f03c23b4401584bb1c02107424e86270076380c4f789af016624c42478a730856027c44f8d57100e3eda247c45908b6381c11d8d5684430e9c1d8828b0b6e06341d685b1031e088424784c705863f740f08ed1005612ec20e89e11ae635ac6bd8d7d00ca40e422c845b1b0208ec6a549e184d23fb44f04fdd875a0e9c1d8828b0442131c161848f0b6e06342d8818f1fc609a47ee89e10056106c25d8fed9fb612746f782931b2d3f8e6b98d6b1ae20a4c13389e09fbb0eb41d383b10516088426382c3091e09a44f08fdd1fc6136426b891705ae27e27f1c18904d2266c3038fdb093a02d448b84df09ca10fc4fc86ef1c453f7613486fb0de227e27edc18d031e27b44f7802a891f0e9c1d8828b044206340c78df7091e00ac7ed8e25098638c432c8d8303c2378c1328189133600e43038fdd13da10fc05a8455122e3b2404f8d629fbb360c0f08de304ca136426389170202367a7edcdf703c2378c6c1825b108622447eccfd9098638c27ecc65900da3f62247c3a707620a2c1108df71b06106c20e8e251c6200ec32c806d091e378c132862f11be210c4488fd9a0ca131c6cf448f9bee107471886590836389401d86050406123c71f823b1ac6041448dc45b1d91123e6fb841d1c6201b432c841b1c4a116448d848f00da19640c7818b10ae42dc1068d9f1fab0a444fec11501f5246e20d8e25083a38c422c866f1bee01b401d8d63049a04141998335011e36dc72487ff202a0492110c5b7031a16c40c781e30056106c20e84bb13fa360c7128e310076246c6f182210446358c71f81051f97119c4cfc64b1d91246e20d8e250076062413289ef133e02d448d8e3f08363894317803b083a38c41178d6308b63f5248dc91b083a38c420d8e2508b2021c4f4884b013e0dbc6b18fb780c2023a4fec5b10b6e106c25d841d1f6e099c31489ef1f9635ec6be804113fa3604377864b08b23f5e243808693fb099c4fe4fcb8312099c4cf841b0072127405a8fcb1c4627f637d86f113f93f5603081b89f97099c48d841d0836387c31486ef0c96021c4fe88471dee13d443788dd13ee0b9c3f186729f6f107420d81891f6e09a44f7899f093a02d46ed8e1f123608841118d5b1c46118437789e909e627f27dbcd7b1afa35c431382210446352c6c0803508ce0184377864b202219d24f0c18d031e27844ee802a9f5b099c6b84f9991c20dbc7c6c091046201846b584c51af91fbe2eb83d70fdd3e2e05c81989ef70f742ef8c410f8a1c7c76746998d3216e27aec1e503c60b0a7a6c16f02e200aa28dc51b0b2d3b3e35986ad0c353b1e39387370c3509de2e18e9a84e309dc1cc82709d370f1405981989c9f125425d40958df20252725c5d90e5631061ee87c28a77177c29d488387720b3444148f78eae1f32471c7571ee522863ab82ae9107094c13948238db20ff43e7481f860a06d2401c5d10f891f9e1e887c48f070b4412986a5017209ca031c7c30f8a18e403186c68e830d6c03e902c8e17) (ReplayFast.packedGroup 6 0x11fc23a8e011c0618bc2178895085513ee0f18deb03c237541d383b1050a1854318818d03120eb42d883af0dfe1b1434787c30f361e34395872d1bfa0da4707815f069a36b418d8a2489271cac3e1442f83c637ac0368659031a062c4488adb2172112c6df853d02fe0d1c8364371831a063c843424388ca1ffc3fe901515b641bc7808e0d0f1a383a08ac1151c0200b4000863107620e9c1b88e0513c21bdc34a84931aae011c02282851baa36b4363862f0a1a126c217889f0fe6090c01f8dfc8927278432d80010c62005400b86950c360dc470281151c0200b46ba84650986380c003848780c211943ff87fd202a2b6c837905d1c1a1c2470744839b7e1d046f54371822a38040168d7507620eb41b886450cb6198432f82c51c06120c68f8d568907088448d437180022784244848283df18c437f84890d1d045600083b1074e01540248053050a04540f783708907005400b8631075e16d421ac6f70d2a418c347437189060e9c2d886ff095e1e643e186c883df36b46ab818b0c8a198432f865d1bd6380c707805f11de36fc0f7853d1f2e0d1c836822590ae22a42264221831e062c07e80ff01f6364a0f7c18d031605da08ac0491aae00b4702847f022a198432f865d1bd6380c70785410539045602985b10b6a1bfc2578f6b044a1b243958534800308840008e091aea0454700837100aa012401684351c0e37540f9884b06de355c24384291c0611840f74429801610a2243ce071aae121c2308e030cda0922243cdd503de355a21ac0551baa38246ba81f310960dbc421889100a636b40248d57005a005400b83a707620a2c0c58435090e380c330865d1bd6383c83688ef068e3e5c6df4487890618d46ea8e0903e6212c1b7884304d618a40ee8dad074e16c41d784351c06121c37d87990f8e38341a183210f6a3212243c4151c1216dc2d885b51fbe382c30d86910ca21c1a21ad001085313146df8d9301fe12f21b8c0491aae01546ea802d1c0a0dc422f8e03098a364c02d80ff20d50dc60248d5700aa375401681efa10a07ca08ac0011aea3824110802d0b6e16c42118627093a12ec08a826b1baa011c0288d571b5a07bc7028465023e08be44f8807000d07be0238d57005a07bc215889f100e011c6ab802d000d07be1d883ad075e119c22d8e071c06130c15a9001098a08e411190271c16383c1b88d931bfa37ac14f834d196104562d885b7084612ec0008d751c120e9c1d8828b1f6d0006110802d074e0ec414585b70b62121c6c181ef097638940008d63008e01144d78de31b6e10a408a848d091638fc71d850d2065045671884351b3e0ec40c483ad022a27f426382c5045e2c2c60a80b5191908be22c822f1c7d10d67188101086a11be22b831e886b049c5854429898610a2219c4c51b3d10a624382210002358c0238de3074e0ec414581ef1c4a360c12d8847101a00b44d780451b6e391c21483ad0b6216d426290271b3e347c14b86930a66109463b442995c6143418fcd1f1c75000624383a707620a2c11081ef1c4a360c01681050866378c02880011c7e0c7c7e58434863f121c1d383b1051608840f78e25005a360c2198de300a2000471f84671b6e04146cf805b06ca04a43fe836f1c76224447090b71bee42d4723831f09863b24718431f8c92192c7268e310aae11cc81040019c4a0414000845b08ca38c471d865f098613140058e471b3e3734051829700b60c7c25e40019c4a10cc6f1846f0ffe1ff480a889115b613ec0008e311df6124a000c429056a000411182391bee195c70c44299b6e38940c485b10b6a38ec29984290a1a11d464780b9186113ee02f8493844637da237c105092612f40478e3b1b9a01848008e308867096c425836f000e08c422d846e83df360c01680550092014c4d78de31ac636dc082843303de124c71d84bd1b9a13ec71f80070116118402f8e310a3e37da27dc02d097a373480090771c6112f602e808a8927001c118845f08df367c21ac4c51c6107be6c187ff0ffa3bdc44888df03de414423d85f10c3a18b418a8e3f1c3239243cd846f1c7610d4718822d1bee017c83285551b3e133c723446f874e149c21d85610d9910d622f8b7c886701246b1810500aa378c0298db7005a10d421984930ffe1ff477b8adb11be07bc828847b0c5a0c5471f8e191c9211bc2418e310f3638ec78087430e123932249c4550125121e11083a707620a2c4f084bd0926121c2d880490b6e12ec30f82691f6e16d42d88049008a14cc016901d1b5e077413484c31c3e07cc20a8843108e203409384c71b2e028c080806701762c340a1800c890f124c1d383b1051608844f084bd0c3e357c24384c31aba13ec24e901d1ab618a402981f31dee23744438d610dde192c22e8674910f126c2d885b5044a418429a44fb897a278411083a707620a2c30f8493090e130c6ae8d5f04d200b427d901d03e6211c406901b0d27028c08080be89f716dc2d8842308ae12ec64644878442278425e83a707620a2c30f85b70b62121c211849d097613ea243c455203a356c314847f08d635846ae86ef0c96121c0f944fb8442278425e83a707620a2c7d6861e892712f41d383b1051608844f08d1f1a8a15b430f8269005a16dc0c081890b62062c79d84230826189c24e84bb13d6305c62485ef098e325c6a685e30b86)) (q (ReplayFast.packedGroup 6 0x63c7688285000a35c40198f99031e06347688d710c4a02b47b287e91b09001631d8005031e0634768863b000e0dbc47080ad1bca02fe2578094800f00bc0034005820a00bc132905102d612ac423884b1dee0014030880d06de237405f867b09361b84363822f0d2a38ca08ac0550f0a0452241c4830cce198c6fd44839ca619ac6fc443180c2112a117c4c3098a36141b28da082e706340c4805102b10456311818d0312045433b904f11ba238480a8ef706de05cc6a58d4f0076096c216903f1aa614246b38051041f0ce40af41158c8e192c10787ff022a05cc110c4c31ab9083e326864b031a063c80a8ef711161bcc33d88e106de05cc6a58d5d1aaa353c12d81e31aa6014420e802a82e700d40038f8c822b35946c28035000d015e34a8eee80ab00046ba81151c0e015c02a8dfd0f1605cc6ab802f08d2001c3ff836f202a3bdc470820f083610747008e030c962132107c78b041e3804311903f017a21342148e0d1bd619143238e0f0c721c240f190d11c15083e0c6818f1da21a2c6ea802b0c4a078c33b864d1bd5082e0f081e3048d05ce02a83a703120eb40c581270822074202ac057022a381c000818d031601540bb8175068e0d6c1af8deb1c1e05cc11087070eea083c214805f11ba355c80a822e82e716d42b68563083a383c3ba864d0a7a06340c7818b086200ac0f08dd50c4a083c0b9805f00ca21646ab8d931faa082a02ac057031a063c02a861f0836120c01581e31bd5187e2b6818d0b6216d40c78e010a8a36b4299850d12ee25cc0154545831a06242d885b502b243f40ab4483822a381c102800100ae01542188d75076206341d38189031e106c768802b050a25a44a989470166092404f890c88631154231822b9c0201ae31d842e80ab015c08a8e071aea000402a8deb00d6088623484631aae0124700406b8c9a1c1c6ba905b005a2374470901506de08bc0038d5680ab08ac0358e030cda381c383802d1b7e15b41d883ad0b6a355c23480551c0210c470785670a8a408426f902704422baa218c21f000e37543ff90151dee40fc21681f51c1a142418a86390f223c7202ac05d08d21c1c0168015075a01540298dd51b5a42ec3ff836f1dee23840fa83211c1a10a470788cb0d2a1f3a214c6490eea19da035c02d1b7e15b470381890b6a1114325845d0a8642e40358565114622ac80a8807045e355c4838b55011a12442188371816a2f82117c049008a38044458dac80af0454703822f0e0e120c0168e051aea00041d883a70b62015c22a8d1f1aae119c2308e011c06015425782851baa10ec293837103ea212c1b784290c121f0c3654559831a062c2ac817680af381468f81151c0e08bc3838483005a38146ab861f0f2e221c02b8dfc8f2f1d0404747078c46189470080551ba9015e3ff8ef7202a00b44778e0f0f2e246c4f48e0100ae01446d681251c1a1c2419a874280af00b40c48dd50e0e015a4f4c02d00aa014c6ea8dad03ea0c541908f1d1c19246e77b9015005a14242168e0100aa37541b881f491df0dbc47086490ee619da443c36f11c21ffc77b868b1c02188c89486470c96382c2618e028d1701540298dd510fa36b230fc06100be01747018deb1b7e19b40054483845e00b470281151c0e35d400083b1074e062c30e863b0c7a18e470082851baa383430f8d5700ae119c3458509085a227c40387f30bea37f43a0808f00be017424147418312062c07e88ae8d17381c6ab84670d151c1e88781f48d17355c6ea81890316093c124874102b636fc18a838d00ba07d4425836f011e03f40e8461f9c1a375470083a7031216c41d785b5008a36b429c83430a1e0c846118c81013602cc591422f9c0a06340c78707005618140c7818d1c0a1c1c015841d1c0604547038001091e380422c8d1f1aae018432586231aea00ec1178509209610b2117ce05022a381c000848f1c02063c0c687070056187c6ba868b1c1a107470184591c0a347c6ab803b110e36b41178124910f06340c481588e0f04540f081e31a3e0922345ce07091e38043118d7500761074701868b0eda347c7668d568d17381c2478e01083a380c3118d7500761d0c345848b1aae1c1c6fe87871d991c1e18a84590c4600ec19a8dd5210a07d2345c5ef0b35187e0c6818f0c2e3d02247c63b08fa10be257843e86e314a42938dad0642383208acd75031e063408a842f0056106c700803b083a380c3098371000218c41d883a70dfe123c70284570c3e0a146ea86c70c5e126c215889f100e1a2c8418d568d1706340c4818f091a26ac4f480b3024e24aa30fc41d1c06106c7008e0508ae00ec30b861f091a355c34580610472088c6fe8deb0122423c3fe8e0f11222b6c7fa468b883a380c2468d5700c2106c7008e0508ae00ec1d38189075a062c121868b0822023407e84db03ad1a2e702841d1c06106c70085b10b6a1e6c3ca8e0d0a62383c2b1850b0a822a5230fc4570d1e088c11d8deb1aae01b41218090891f1bfc20e8e0308363804309863107620e9c1d685b1075e12240f787990f261e7c3e18e0f1bfa1b141428223091e37ac1b48535869a28ea217c11506e2000431883b1074e16c40f08615050a10bc70286ff09121b1427dc7990f8510be6ba81e11baa00e41d383b1050a185408a8371000218c427d868b0d8e126c22a81e11baa) (ReplayFast.packedGroup 6 0x358422b865b0d1e088c6af82390f26418c6aa8d5906d210440038d6882d711540f083a7075a0ebc2da816b08b611947178e2d0cb61a3c11182390f26418c6f88e1306d210440038e3682d711540f083a7075a0ebc2da8e1f1c46117c32d868f0446388411c879320c637bc7088369082238ac003c34d080628e2002c001076206341d3818f000a001c0568ed1050a02fa056c4c30176119c23080ac8177357422c8d5a800f001422a805500020ec41d3816b050a12ac234846708c2001c6bf8d711af635f4019863b095e0cac21d84c51ada149c33d8d6b1b0e016c08c4007805e04142ab80071bca4144425836f1fb5001e26286e90a3e001c6ef80bb1b35147e3748ddb0176365a003c6e9098a0e9c1d7863b091e12bc029843b0a4e0d0c0038da91b1602ee1329051205a3f72003c6e907620eb426282c7020a00bc0c480bb04ca363c051805b052e156405c8cab0a3e001a2accaf709ca307a28fc0b90282284c50a82be81771ba4082802f0a3e202c77b90511b1e028c02d82970176276c4ef8c7302820afa28fc105005e1ffc43684bd1fba0b8c6c6851f1261155e082802f0b6e16c42da90df1c3e38cc71682650c4a414431d84af08761ba4323884710963bdc293886f06de237471a82e3097a19cc3b78291052a371c71b821b1be112ae0b5800508aa01540008d4b1aca354c374864704ca189482888471dee21bc46e8fdd0ce635342628d5d08ba11646af8d5b0c7612bc21d85270ef6359a0b5c00500aa0ec40c683ad031e3b440b58d4b1aca356c37484591aba13146a682c702020a5c0c7818d03c21074015818909562c6c60f81f918fa02e426c8cc88957063c0c681e1083a00ac0c484e509ae2bdc58b81f901722c0a0b5c18f031a3b4402a83b1075a119c2308d7b1c4e387c0828647098a0b1c6cb80a300b6439c6f7821f13dd001e3ff808a800b0154002800702d612ac01781050aae15644cf86208ab3155c0038055000a05ac255818f031a3b440f0868b083a00ac028810507620eb426290270ab21ff41b788910e9a23843b984730fd2368402d88d51bf219b4810800b0a7a1e5a3f4c6e9216a330c14b8d968f2f36846dc8dcf11aa04bc6fc816d068e40c23b9ce3d216a3882365c05b00ba366c0058d8c8ab300bc1b2808f1b3601742ac8d8c8c4300bc0c7818d1da238cc70f8a732169155e0038055000a05ac2558105005e063c0c68ed1000218f40f0868b03121a542ab80ad0826188c26384c31b32028c02d83650ffe4054405842d0856142424d86c704be07e40fb80bb0056057c6d88143028a242c15f4557800e0154002816b095604143cb44ab831e063476880551afe35ec2ab84ab1b09155e0c7818d1da235ec01a862300aa1ba432390b50d96236c6be8adb20f512ae01a855682d7015400384ab0dd205ac6b88d850066155e2618d7d0aae267a05fc63b017d155e263867a82d7015425586e9000e001401781050fd201542db85b10b6a1dcc26185571bca05ac02d81171ea512ae3458055000e00140008887005e041431084ab11de1dce3b98dde91df0e9c1d882850312130c23985571866324c05c84d91a39188632580610dce023c6ef836f11c219d4866861d0c42376c6f3847d095e232e293843a910f35fc6b8862500661b2c6be864b00c2432a365c4c31b0a155c32380fd0cea42cc36547e9933e12ae33785b70b6216d486f816b0956017c02d805d1c6637c46cc8dc722260d6c12747759c3e1b9c6ed477382d612ac02d8e3d099e366a365c08f00ba15646b7468b8dc2001c002805500021be434586cb0ee6191433d477380021be437080550b6e16c42da87730eea1e5c86f84ab1c651e5e017899e8eeb35c46be86e780c21b9a3b9c0010df201540c6818f1da21dcc6bd8d851afa00d485a80611fc51dce0c7818d1da21b843ba8e271c66192c3b94775831e063476886e10c8e1dcc70f822f0c8a365a3b9c02f219a23841b78365011e01843228d988d9706340c78d7f1c7a38b401781050c8e12ac0308ddf011e3b441b78e2111c24332345c0010df21b8402a8007000a06340c7868b1afe38f432384ab1bbe3b4471090cd11c20dbc1b284c51b351a2e00086f909ca155e262847300aa0ec41d383ad075e0b1c33d8b15126219b481890210016155c1b5821f07120a1459582cd161519ee08181051ad5001e002805507620eb46a58d5f000e359433d868b0c8a11cc6a682c702020a5c2728b148d1719ec0038d6500aa1ba40028d5f08e613146b283b1075a35341638297198519ee02a80071aca00146af8d4b1aba08bc6a686458312062c30fc117115d08be0518101112d088629e8176800f000434a8d4b000e356c01d8623000a357c02a83b1074e16c437984c30df2357432590cd11ba405477b842d08564144284849b1aa618f436386c30f8608843c787091ff21d0a110cd690ee60456263910900ce3532003c0051abe352c02a8001076206341d3818f1da20a146a9862520a212ac77b8d6511ba1a5400381150dc219d4324864b0c9a1dec3c38d691aba35546b38d590aae431208ac63b095e1b1a002c055031a063c08a80051a96356c7688d5320a212ac77b8d6511ba1e14003c18f031a3b446a986251eca0882002c0550f0a00146bd8007213102b62618e1e800f00bc539400580aa00041d8818d074e))) (q (q (ReplayFast.packedGroup 6 0x74a13cc2151abe17bc22280df0b6e06240c58a7503aa1004268800500b2018c6a580a301d6204c4388211042a357c00783b1074e09e424784df05c23584111828513d10b86222864b0176425a13cc0631aae352c6b1826905c108462228d4b0146037c6ab8063000a01640c58d5501060a4c32c821101d60d1c4088179114a21fa10ac0050e82355403e8d510a8615b42da84450aca352c6ab83b1074e085414b8d650d26001403e8d4b1aae01641d883a704f2358411182851aa6099422542798d2a01f46a8854300b2007c22e864b2076228c4548ef711c2414446c8d531ace18f410f8eef1ab21c243c58d6904f219da10ac0050e82355410a89008d270a2c6b182691705112e05f8d5b08ae35442a1856d0b6a11142b28c9108964284248444b893612bc6ad803b08ae1a4c404880d15b62264870844a9203001403e8d510a8615b42da84450aca018c58c89011ac2117426f8cc0920306242b685b5088a001403e85651aa2150c60e80631632352c1d883a709b2088c6628285017231e23a0c0051aae19646a580a300c60164873409b8eae158a031c06301361d0408081031a951d0604d80fd000a003c3a08d4b1ad601ec03c80771afa35cc6b789071af229d46bf845f120129d60c4818b115d241e0c4818b028e0a744578d7e853b150c14e4147831a06240188055028e35b23a0c09b00c603f400280590312062c0828d4d00f601e403b8d5d1aaa35440e985ef1abe150c3a088ab10b215123a0cd550cb211322a2c55506e3131c6b2409b80c60014038807500de0dc468f809b1afa04046cc43719ade04046c6409b80c600140378371031203f40c581d1075a0e9c2a18411000a01c42da80750aca026a1b8cd7f0202366a04dc3ad000a01bc1d880730586018c1d38b97059e3b645c1406381fa00141d88189075a16d40c58d7500c6364c07f8d5700e201cc03a8d1f1b7e0b0c7018e050aca150c0e9809b181602d426a8c60813703945cb406380de01ec03b8d571b7e380c07e81890b6a062c0e987411c0a15942a1890716aa139c1b84005800a026c2458001085e027c04e83b1074e06241d685b10b6a062c0e881d309de139c20882370a8a0e4c1c682850a66018a405cd8b098a36c204dc0050136049c405409b80020e9c1d8800514ea011c142842f013601140c483ad0b6216d40c58d1f03a2074c299841107260e34270806380c61b22539caf714e611642318e2c95ef387c711845d1c4129ce5398e2e94eb41d4002442f8c760124240842e94e7115c71c4a3b8b6e16c42da8d7d04ca437a513cd9d052637d2512cdd10526363a509cdd1216e3782508cb3315f602e458549fd83c2011c01549ef87620eb40c7818b01f6133c16249eb831a063c02a8ed1110d001e1d385b10d1e001c12249e98c621a5437b865b06561b1247cc08f0ffe405447c842a93bf088c6f840a98ffe405477b80a893b70c6c5d249ab875a0ebc15a900106d524ee02f90af0aa9249e38f87c2924313146ce491b9fda372a465c47d1195242e6b98df91be208bc6c848ef86561b0a46dcd7b1afa35fc837905d1b0e1e346c44887805e00d46bd486d845a1042405c189031613540e948018b6e13423b7c4d90ede200458482d11659200616682d5161d1dbe581876f16351fa681186c48edf0b6c589468b9c6a394483e8da28cf7194476446559af2384c7088dd900c218bc0dc4005800a2782310cd891c56096c6f444fb9ab20e9c1d684110dd6100c65e416b91ae0832003c79b0f85001600086950df205ac0038004895712ac22f845b1c4112ae70f84651c590cae1d385b109f50156019802f1ae1001e31880950d8a196c1d383ad0b62134c347905f0f850016000816b017e001402a8d811ac2388c0178105000e378412d862f10960dbc11081b906ca0184195422188b61882003cd610df21a5431e80070442018402d832b9c5e133c6ce42218c7a025424d80bf1c46023c3ff9015085617c42618ec91c5d05ae000800500aa0ec41d3828502d60cac6c0825f0d2a1be431e80070442063c0c68ed11c46104c082802f0caa130c71780610956023c14887fd098e203c86c8d9c8cab38e472285350c43130c717453580c236947804221831e06347688e23098638bc082802f0a6a391432a8061031a062c04787fd15b6231c21882211b9514d62618e2f082614d40308105005e023c2558801052221bc17045358312062c200851f8bde0752255c02f00c2023c3fe880f15b61ffc2638d9d1d9240ec77d80a301d217ec6fa82bf0436059c6e5432b8002196c21d832b0f2607ba21dc3ad0f990cae32d816b00aa000437c83a707620a1431e818f031a07841d6832b0d1e08e411181f90056131c26f867b058624ec49082d50822249a195c055000a000434a86f9074e0ec4142863d000e063c0c68ed103c216c42da878d0a621f0c0fc802b1ff206340c4815f0d1a29d453d8a271b7626aa0b5c055000a000434a86f9074e0ec4142863d000e063c0c681e11ac20cac0b581f9005505ae0b58d5f074e0eb411c868d1ab210441a6c789080629aa195c1e1076206341d6818f044607e46aa84c7005635341618293142105ae32d81e10d2a0eb41d785b503de12243c9879f044635a46ac836920c614d46aa4007831e063476881e1074e0eb41d785b508aa130c0b58d5d1ab6) (ReplayFast.packedGroup 6 0x3fc50884691c7611c431f8e4906860c8457c8b0501722c82238c18f031a3b446f1811f1c7e014c6db862502d6360c01c821f1196392419081f51dee23742f784f70dc21dec339421f843e05ae090811f1c7e06240c5847b1c4a188c2388e310986391c0b5802d0086012c6b18db708ce12c42159037093638ec06c847d0bde13dc17d81d68963191c23d8e250c46405446e90c082d7047c71f84711c62130c7238647083a11ec7128623031a06240c780d306fa00ac262825f1bee07846cf8de300ca0a7c020816a893b235c46f4471823e38fc23d8e250c4606240c78471093a12c424d852901a6097c13e8de30082412444f87f311bd14a624e847b1c4a06240c580430096358c6db80610252149e4578e3a8963192c23d8e250c4606240c780d501b200b4021804d04be358c6f1806111be0ad4421447b809e11ea24ec46108b2358c712804308f712c47844471823e38fc23e84b11c4a116423e84b11c4a126c08f8e3f08f611c46b1447b8c46192c01a847b085511f61d883a70312063c06a80d9009a0a1a23dc061112a0ad656d900a843f04ac000411f88f6087c7ba8e25006a0ad4704849d1b6e11f46f1862f023e37dc1168e19007e210c4258adb06de08c46cf84c5098e38c47238061201d047e1d8821f056a0e9c24e8db708fa0a1c6f18e091eea389402f8527023e225444885551fb2391a08fcf751c4a18bc01a8189023e38ec2948e3108b61964764904901fa126c06c4529898a40046cf8dcd020612f2293c05f0c5e00d43ff87fd202a3bdc448811f03ea155471d83211c8e392432d86fb0f3111f67ba8e25006a06340c781e1009a088c0158df7083a017c23e449d856a0ec40c683a70312012c225828703ee055a23ece3108b64152225c189031e034c26c80da856b3dd471280350312062c0918229046a08fc6fb8de31c32017c317823b1086212c448836f1136195c726844b05e60ad46db804b1e1213540eb42b5806a047c15a809088973dd4712862f006a06240c780d301b2012c24d8db72092047c15ac45b1c760ad4718423b8c5e06240c788df007e097c6db804b01a5087e6c18001089638c426284c31b3e391c051823b1ac603fc02d8229043e37da225c0011b06063c0c582291bee01b432c844b1df622ac0958859100e083414880fb1b3e0d9423d444b800208a46fb806d1b0608ec6b189eb08be116c71d8e2520d208fc31a844a88f708ec6b1444b831e06347688189031610d407e80ff1b3e03ec2f782ed03ad10d66f183a7075e386419d808b0ffe1ff477b88910bea195c7248e4d0f1e1c24293874284770ec41d38189031e08ec1208005050e047402180d286fb06340c781e3010200aa1b8c62f00823b4c46f416b82d6237a171d0351c3109e611c8e1884cb06340c789fc843f0a7c3299004811b115404640e783be203c448820d0412039c2fc81650019085670384611c05045623384691c4103be0c6818920a502ee00280bb1a9a01e46aa80771aa2045410a82391ab20d2c6a58d5701de358c13483a707620a2c1d783ad06ce018c08b8b06842b00146ab80bb1a9a01e407780591ac6352c6aa8d5303e6210c448854481df355c07782150dd6359210ac695022a196c07786e10c62001405d8d4d00ee354403c8d5500f6357400e801f07620e9c2d8821504720a14362800708aa23240b08d68842b01dc6a880791aaa01ec6ae8d59069622cc42b88a90cb20164826844d08aa150c1088d5e81df045400280bb1a9a01ec6ae80791aaa196403b8d511a96355c0318059075a0ebc2da80ef04ca354c11c8d5906ce0d2c10a86f7043e357c2b2854319e908566aa8d571aca0a5485e40ef822a001405d8d4d00ee354403c8d5500f635746ab806300b216d410a8d650dee087c6af85650a8603bc59d421f822a00142448210842b0a544358554842318c400e801f075e16d432d8434822b001405d8d4d00f235546ab80631a96045414a8370822b353403c8d571ac2093408b8d4d00f2355402c807b1aba1964106885310de04546b188511dee41446a9863d001e06240c5821104be424c10142119a9a01e46aa805900f6357432c820d10a621bc37982e28177355c00280bb1aba02046aa8293075a037c1d882c31a960e9c10882150516358c134821f18fa1b942618d64843f0eb437d87ce842b084437f80bb1aba00142288215042218c405d8d5d0cbe355c00280811aaa0a4c03f8d51075a037c1d882c31a96028c0318059074e1a3c10f8d5904721e541c582851ad20d4c63a421f852635441a590e4842b084431880bb1aba197c6ab800501023554149807f1aa2352c02c800f04be09946a982390406356418a834b0412215423a86ff055a1a3c3b6837c8423001405d8d5d1aae02046aa8d4b0146018c02c91071ac1045613486ef05c502ee1088d5704f20a5c6b282151abe111420a8d4b0146001400783b1074e0ebc225821f044635646b080bb0c86123c23e844120b20a2c294833f040502ee2228d5b01761e1c08a444b8cce001403e8d511a96355c02c800f0b6e0ec41d385b1075e0a146a982650072112c6a7847b1ab2093c83486fb0912356c3cc89e91ace0cf46b184bb063a127463f447b831a062411681591ac2142429480bb15c6356a225c03904ca0774097800d1086414423d8d61045a3562170c1890316)) (q (ReplayFast.packedGroup 6 0xbc07f80391bc60a341a18435064208fc70482c3052626bc6394039a0d23dd41d883a7075e08d411c828b067e3d7a01bc0491c4a00ec00780e7006e358c019802f1bc6360c32188f4806f00ec04b803b00ea38c4073803902c60124712800f0b6a11ec6c180371b6e03bc0a14039817a012471280fd011211ec6b18d8300c600e41198de281cf02f40248e250076039c07e847b1b06018c07f8d6300ea347c1208e311c76117471f40e78246058c01d85b501ce01d468f8e31028738ec2b290fa81cf0124712812308f6360c051816301be04646fb803b00b2358c041816b0ffa050c073416b807601640454123823237dc0248e250076016400780971ac6048c6c180a302563824149816781ce42b2091cf7511ea048c321824882870a7c0a14119817a0124712803b00b201e404080731b3e38c46b1846108be38fc71d8f7520d241646c18db71c9200bc07f82230232378a05ec03b031602f46b1816b00f2020403e8d9f1c6237340ff80fd0242360c017836501461ffc3fe8adb16ce105402c8167057e17ec764416782ce40ea0ffc03b02d60204718841500fa373403c8d9f017a358c0248e2500b2062c23d8d83005e03fc1b280a3160224a43ff8217057e0594594416b817a358c0248e25007637dc0ff8d9f022e01ec03b847b1c6237346c1802f053a08240b58e3a83ff37dc05e8d630092389401d81ff1b9a01fc7188659043e11ec6c1802f01fe3b2210fc12b024238246c19089119907fe06f8df7017a358c01d805902c6020c0ff80fd025604847048d83052600bc1b280a301ce1ff20ffc0bd1ac60124712803b00b211ec6c185010287130c72340bd831600ec02c85b500de01cc03a8071024e347c6cf8df71c62373471d85650cb2150c85c8c5f166e22ac072902a809300ec0a180731ac600d405e8e0900f2367c08180811c62012402c800f07620e9c0c4818f011e1ffc80a8ef703fe17c4325842b1c7e126c1118de3050e237c06d89ae83ff00ec0a180811c6201e46cf8049017a38240398ee91ac5050e05e8e09009200ec02c8df70286358c01a821f1c6219640ff82099c1237dc6b18e31041238ec0b186450105087e05e8e091bee050c6b18035009200ec02c83b1075a01ec03f8d9f058637341498103011e2c543fe812101ce028c6c1420980b2196414e81ff9b9a01dc7bc8d9e828737dc05e8e09009200ec1d883ad0b6a01bc03a80711a3e367c1618e311b9a38ec2b282930a86330205ec049007616d405e8d6300ea01c468f8e311b9a38ec2b28bd6817b062c095818905c600ec05e8df7010238c403c8d9f006a0124095842300b2003c0c485b1031e02443ff87fd1dee2b6c83e8e470dfa050c71d85ef09ee393c069823b04fa378a0a1c03b00fa37340408e312172192c1148e3e817b00d4024803b00b205ac71d81ff1c32050c0488dcd0ffe1ff41b7807f202a224456d88e11c6241bc32b80bd1c92393471f865d0e121e347fa41ff831604ac0c49034828701240b58e3b0256050c01d80591c320d2c87782351c7d05ae0c5812b031222ba0a1c0490076378c317803500b2003c0c6818914ea38ec04887ff202a3bdc2168bb503ea14246db831502bd012601d800f003e0eb41d780491ac6119c22d803508ca38fc7188e3b0cbe0df403f8df71b9a050c6f1862f02d61c0c11f87991c320d9c724834b047a1db43b8868f1c9a180c80c416b8076007c007837d1bee378c03f8dcd00f6367c02c83b1074e38241438103052605ac6c180a30abe039c421416b8076003c2254143807601fc6e6801f001e0df46fb807b1b3e016411a8e0904f2047e149834b04623bb41044049807601d42378e308077047c71f80491c4a00ec2338463063e358a01dc16b1b06047c71f8001043e0124712814303ba367c05186230076104c2d885b709760ec41d3818904ca358c07f8a1115f624a4146805103fe36dc58f8145028210b402d90dc84cb050c0248e250b6216dc0b584bb1b060ec41d381890b6a347c02280471c7614cc6db828d0a1a30c468d80b9191d07760c7818b03b9050e0248e25043e05ac000811f1c7e063c0c5814303bb131407d8e310566192c22c8df700da0a420a1c0491c4a087c0b58d83023e38fc1d8818d074e063c6cf81dd08b2119c7188d63083a130c0158265051a050a0eec21f02d6360c0c6818f125603fc0508d628287367c0f18df7076206241d68e4705920a7c48e89a101662772024c1431ac6087c02480a08287047c71f818f031a106c024802b03c637dc326821f02d6000402f81431b3e131471884610521050e0c7818d0836012401581e31bee087c0b58d83023e38fc1d883ad01be03fc49584611c62130c72382c9053e2472024c16b1b06063c0c68ed11bc6087c08f8e3f031201240298d631b6e11c421c84b11c6213146cf814308d229d471d414380b603fc051803903ba0d9449681428963047c71f816b1b0600e40ee821f0002062420a864b08c201841488d9f014603fc1b2814395f62cd43ff8143057d0a460c7818b052111c60c7818d1da2047c71f80491ac60ec40b583a7051a087c0008d830312062c2388e310c9611840308a1101fe367c148c0fb05220acc224902f1bed11c60298db70092358c1d8816b074e063c0c68ed1051a378c10f8d83023e38fc0c483af0986391c32384c51b3e) (ReplayFast.packedGroup 6 0x97c6ed86251fad03ae3258061208e42d2041c001031238cc25b803b08f60364016804d1c3e097c6ee90b5113a021a001c02f0106078c0758003133e38cc32386e902862ce485a4143800206340c78e1f0836013c01580a900b219e2094c25f01b5044e25b8189031e044c08780d48007078c000818d0312063c0168003006a00cc09486e90152225c08980790056106c3ba805585060152054c5b7031216c42da818f21be02a470f41298312063c71380a91bc9044e0c4818f1b2e02a46c740eb805e00040c4818f0226028e01680ea810700bc0008189031e020c32680a31c0603a476480eb806a00cc7008dd5015312e414180da8147020c326802f014638cc05480e9805a3b22054c0a31a92017c0578001030206240c784b70076036c08782831b423794019813b011d028e326805f052a1ba44768554810700bc0008189031e37ac6f88df90dd21b9c6e88283009a015625b80da805f278426380a9000a016400f80630002015431e802f1c5e380c6cc8d7d0146020c1b287fd1122203c85b8df100fa371c07480eb052e38cc34a86671dde085c37c869500b216d409181290d8615ac26c84d321c5048e34a801d003e0e9c2d8808d82c210ea041c45508ce023470f402f800a0164031802f0c961184781402f800a016400780630002381c6c08d9d005e048c04787fd1122020c6e5807d1bea196446640838002381c6ce8d81000a003c091822f1c821a540318059005e023c3fe880f15b6028c02a863d0152007400f8085074e16c40b188c7010639143338eef02c21be4094c6950d86134c3b1876109b2438c07440558152001402c806300020154094808f0ffe3bdc0a18e2f1c0628ec0438ddc8287018c02a8001015204a44cf8005010a092410c807d00c6016402a8001015204a404787fd15b61ffc77b801d1c0e37846c08d9d1b96096c0dc822f118e388c3168e411c8a04be8788e4282533bcc002800f042a048c22a8e2f1afa119c2348e1f017e155a091c46108be116c71c848f1c4504666c7907d1bc9044e10a8e031c0e382c3238ec881530014042808101520922077c46b00d5030e70384671c0102f63298555041a0a7c6c940a9800a01ec040807f00b2003c03180850002093426180c30152382c7008deb1b26381c6ba84670a0102a605e80a91b4236746c890eb1b2d02a605487fd06de224447080e711aa208472040e79bea37e485a8dee818711ac04640bd800211540468887018602f42338def1b8a235442b836f097902f606188871b02372c6fa8a270179030e6ce84671b2d02f605181668153023c1b28146811b12bc0a44089921637aa028c63b0836377c23481e30b6e06342d885b5031e014c1be802b21be01f43258dbd0a8642e445388c500a212bc22140518a1214bc2c087811bcd011e08d8004807712dc7844039874e16c436486c70c721f0a01bc18d031e184c30a802a800300dc01d8d6308ee38c42468e3f0c96122c71d80391c4a00046f1862f08aa06340c58047112a405456d88dd217210a47b28dcd1c9a1e2c0388e1906be05d2023c0370076358c2458e3b007238940008de30c5e010422a818d031210b45da85091b6e01140ac403b807238940008de3008200dc22a803b1c62011c07e80510912267c71f4051807238940008de30c5e010401b845500a21ffc80a842d0a121ff456d8ef7007638c40428e3b092241bc7808e491c9a18cc3c6870901861d0a028c04701fa00ec7188061007238940008de30082023401b40478312062c293803b1c62018401c8e250002378c020803708aa024401b8085007600e42b684911c6238940008de30c5e010422a83a70b621ffc3fe901515b641bc2168f011c92142472686330e121e34044403b807238940008de3008200dc22a803b0122011c6db80011bc600dc01c8e250c5e010422a81890151011e01b84751c7e11cc71d80391c4a1154094803b80b610ca000c0391c4a00dc22a803b008e01446b18db7017a38c423984751c7638fc4458001113e201c04940bd8076011c6b180391c4a00dc03080bd1c76122471f864b01ce0ad43fe40e7806e02f471d84891c7e000401d80471ac60184016808c800300ec0238d63001e01340008d830072389407e80ff03ba367a05ec03b008e1114007804d000200e401b856d046a124201dc0391c4a00dc22a803b1c7e123423a8d631c6200d4030822301222ee46fb40898f8a1cf2024c0d500c500ee01c80370b6216d401d8d63091601242988173006e00ec6b1848b1c76012472487810072389423b8e310c960222024c0370076358c23b8e310c96122c71d80391c4a08dc70c878b009202268278db6809306340c4833902ad00ee01c8e250c46078401b8455031a06240c78035007638c420e8473005638ec02c81291b6e02443ff9015085a41bc284820f1c9100ee01b80850cde00e422284910c96389401a8455022629d201cc0391b06048423d4039806e12046b1802f08d638c4030847f1c7e192c22a9056806f00ec00780491c4a02f401b8d9f00f601bc03b8e311ac63734230845f1c7e38ec7ba863520d241646c184411b6e392401c802f0a1204bc6f1862d0642052a01bc1191bee02f40248e250076016400783b1074e0eb41d780df006e3734038807f1ac638c4230845f1c7e38ec7ba863520d241646c18db71c92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11940178df303de1e7c122402f88ca000c0078005009a012c1d883a7075a0ebc26184c5204e407c116833b1356366c6ef8db31c7a385414b831b1719002e0078005009e37bc0078005009a013c6ed804b1b5e000c22a865f005a000431883b1075a08b437f84c5204e38443478d97203e0c6c3b68231068e429a001c08500020ec40c483ad005e000c22a834f018600c42308467022a12dc70f8051001e00b4025804d015a36bc6ed8e27098a0b1c31286e91b2e016c08182970ab2022c49d87ff0ffa37bc77b874d0cda408480f81f5001614f41a3814102da3712028c41d000206240c7837d0076036c6f7810f04be0a0c3268d971bb6233401988d7010d00c6001802f000211541a780c31c4600c401cc121007500c62328e3908b638bc01a845507620eb4007804b012608846da8e41098a3674163805b011624ec3fe8df50e9a19b4810901f001614f41a3908b1b95000e1d883ad031e062c0018e07010237d40288e2f0062003c01c80fd0206367426382c501f500e632c80e88063000c0408df500be00bc70380311c4600d40428001028600e40478de10ffe18f41418203202a093419983351b6a04947214051800602046fa805f005e381c0188e23006a00040c4818f00a2003c03d8143007236740478de10ffe1ff414190151122036c832849b21c1014620e8003005e06340c780511bc20784026802a80a30144040c003005e381c0188e230316020420e837d009601346da8de10c5e024c11380831c2e017448d409382062482041c003005e381c0188e23010210741be804d1bc218bc0258db5006a00040c4808f06e2089c3ff825f1c2e405477b842b085a04945da81f5093614247218e39062a036431c879d0e86184427286c6810300c47118035000206240c78e2f00c202046f08283009a036c0a1849b11f1020603080311c4600d400081890c5e00e40258db5010203f40818d9d096e131c06c8e4104be194479c88de810318bc03080350002062c04782270ffe1ff470b90151dee2b6c2168125176a07d42848e431c720c5431c879d0e861c2472288c7123500e60188e230c5e00d40008189031e050c04783710ffe097c80a88eb01b500c6000818d0312063c20d804f0972036c784825f050603f46f08033006237d40f1837d005638bc02c807900fa023c6ce8dcb0ffe1ff477b8adb11be41f4463862d1c823914241812e806300cc07e805f011e1ffc3fe8ef71122237c2f888cd021e3672001c02f010a0004001841d010200b401a803300620df407380388103000c261802f0006024c20e808106fa013c025804d1c02389c3748083020613146cb4081805e000c04980810002039c6f7811300be38046cb81030152023a073c63b1e9d02a6700893101cd020600084b7015e06040c4818f001e0164040807b01b63c2414180fd01de376c0478d471bde04ec6cb4093800600bc0008189031e108c04980a9001e016403d84b7098600ec06d80fd04be0a0c04783711baa289407340a98006130c04986230846000c20e802f010a02a46f5805f029201341244149800212dc0c68189031e00ec01580db01fa078412f814786e23752054c113126202a402d80e70206023a073c7fd06de224447090cf01cd02a66c880a900be2d0a089c10f13dd024e001841d005e0df40268093098603f404283b103120eb40c584c5058e407c127838903a103ae6d681031b15024e0178003083a0df40258b39012636b485a84c31b71024e001802f0c462ce404987ff0ffa405477b88910e9a10b444584c3083a0df40268623009602141d88189075a03ac163901f049e0d6c0898dd51c0a07d42398145169d044e33686cb0102108c85a87730f2e11cc29e902081d7111406f80a9216a4092054c5b70b6216d42628f528107062c6ed8daf0c4a389c323867511ba238477b836f10fa12f48084051810a137201ccddb1b5e18f4141820306660932001c02f0002000c34a8039010600b401a8033006202a40008189031e12dc08980db0506376c6d4863b0886123c2978ddf00a2379c5098ecb11b1020e000808301d6050e07e803a81d7020c4cf80010312063c25b803b021e036c6cc825f0506016c6ee808f108a021a041c0010d2a03ac25b808281d7013400785b70b6216d412f80c501d63bdc04390df133e040c2638d8e81d703ac3ff88a3011e040c47d907e81d7063c0c5806100be016c6f88d99058203ea041c04d0096013c0c4818b01b203f404187ff011e018402f805d1c3e36c46ee8df11b8e188c1138fed1c25020e0008ef7010636bc3ba8ddb0dc218940fa86c7064218e471440839dee40540008623085a14244cf8db11bba089c092888b03ea384c71a8e2d062a1e7431c80930e861b1c1b787090dc2238471b8649219900e60008189031e380c030864b0106028c04787ff06de3bdc47080eb096e036c38386750dc200e2075c00104be0a0c0438dd4814706240c780a2810701840008189031e03f4041802d006a035425c8e00810703f4000803b01fa192c0c4804d1baa03ac0278e010e0e192c2424003805e000400180fd0106380c030803b005a192c0008189009a375425b80eb81b2097c0a1408381fa00040c4808300c2192c07584b700760364016804d04be37940a1cf39010d03ae325800103121ba407584b71e120364016804f009a) (ReplayFast.packedGroup 6 0x3bdc46e90d48093047401d403f808218bc46f40318b6e01bc268400b8d760352001c001001600fc018800300aa01241d383ad045a022a024c0010006002c01f803100aa1154318808500921bdc32d805d13d21a3c040800480930004005803f0062000c024805580d612aa024c0310312062c30f880080631074005837d010600140008003075a012432f803f08aa18c437f806b0d1e00c46f784651be61e4c3e84031800600c401f841d00160df40418063000a01fc03d8001075a0ec4161804900d60154318865f08aa1bfc347808700b20214046808f04720e4c77980070ede1b22047c08f08ca24ec713408f9b92047c70a408d874e0eb43cf808b882206240c5851e810f364449d8da0810700040058038807f00c4005800100060ec40c683ad031e1bfc02a803f083a0df423a84c50586130c4988a0d198600ac02c807f00720eb41d882c31262282c5078063011e1ffc3fe8891101e1bac2db85b10b6a36146fc8f5301a2373a01fc0010006002c02a806b010600c470f803f000a018c02c808f0ffa224404380791be215542638e32810f020c2d885b70b6a0004001800b00d6387c01f8d7d00620154031800500b2023c3ff8ef704b6437c3fe8891010e38cc05e89de807f00040c4818f096e00ec08780db01fa3664141805b1bba00cc04787ff202a06240c78371007e4122024c01d0cbe107431886950dee186c2288048810f0014043805c81070004001800b0106015601980350312063c035888700aa376a041c0610016000c0008189031e020c045806b096e00ec08780db01fa097c141808f0ffa2b6c08c83711b2e41f4713408b8106000400186310d2a1bdc04584b70d85022e0058083000204840c4818f01aa1b040694089803e3bfa041c001000602240418087800a18c432d86950dee134c09186c281070184031808f0ffa2b6c44880310006020c0438ec90be219446c281b904460462044c0010006001402e806100c6023c3fe88910062002c31886ff00d6020c043866100c2023c3fe8adb044604643ff8ef7202a1114347822d0caa17d434587990f1a236c310825b0a6a3882043c445011224c4053408380c6001403c90731d9219446fc405d803a007c31886950dee196c30d80498d1e0eb415d40318002002c0188e0300ba01840018189031e01ac70080490912020c25b803b01b603f412f8283028d020e70280351c0601842da800500c6023c29a87fd0486121c707889115b619747fa8deb042e01f42b2876a80930004001800b00d6380401a80311c0601740308049093612dc03188f88093000400580311c060174001806b1c021bfc3188189031e020c702808701fa0122043c03500c2023c29a82431ffa383a041c6ff0b6e17bc27b8121022e001410884d080d711fc035405d88aa116c11540318016000402e80311c0a11940778e008063017422a803100f6364c20e800b06fa37ac02f80030002084470580bd053e214c408808300c643646ba4083883a0df432f80850312063c25b81ef01b602063cf828304890176018807b1b261074005837d1bd6017c001800100ba381423c82111c16140405e8d7510ae028c1b78143011d0176018807b1b261074005837d1bd6017c02e8d750a02130c705405d80620eb420e800b06fa01ec00e8deb00be000c32f80010c62028c84080911c021ffc3fe9015112240fc05e8e0d1c161a5430d87090f9900c620e800b06fa37ac02f80030cbe00040c68189031e00140158037014642040f08e011baa18bc01880910ffe405477b904911be00fe24d8128806318c422a84651c0a1bfc25b88ee8017003c002804f00163804018845b1c06130c4f04031801e0014025800b1b5a01346ea804f1c0200b400180811c0600c41168dfd051e00fc702805d200236fa018c00b010200c47014081801e0014025800b1b5a01346ea804f1c0200b4000800300c200fc6fe822d010e37ac70580811212364a005c00f000a0134025804f005a000c000800b0106022c0468093045a02a403080c5019e030c048803f0ffa2b6c08c40c39c4e030c6cb40cf801e0014025802d1b7203ac33d40c59c363654061c651202d00fe01f8805109502a670f8db11bba3664709862f0206089a049c0030106003c00283a703120eb40c5810d10da0742046c661001e0014027845509561bfc25b832b0d9203142f784f68117000400180830cc2003c02880048107020c00580010006022c0078005009e37bc6f8845b005a37e40408651202e3642041c00b001e001402780030002081402f80830956022c0408931011a1ff44488555041a1964719408d805a0242045c00f000a021e32d80508107081400580010006003c002804d010a16dc122879f03de196c268808187620eb41628005031e062c08780fa8017000c0428001001608140174051802a005c31883a70b621a5437b808d0d86033c362400b800611140078005009a012c02783b1074e0eb42d883af0b6a002c018847509861314813901f045a0cec4d58533010201446ed89db1c21020600780050096202c0758db9052e048458a405197aa01440818d9a80a338846ef8e150c5e089a01fc62f007d00c60018085000200be32f800f000a0134318818d0b6a062c37f84750dc61a3c122879507161e7c0ba85668017000c32f800f000a013404280010016)) (q (ReplayFast.packedGroup 6 0x74a060c29f01822f2a08ec071023903060608c01071e0ae65ff87d303de2ff2005c00b0509030614f80c1179500ae01581ba818303041e98410856b2094799828a84870c0c40e40c1853e03042078bca81eb03d43e9813082a7004407d404980ae01243e7414f980204ce3bb8bfc81830bcc14980c1053e0bcc17b8c011a1e1f4c0338d110eb201e2060c2f305260a7c17982f71a1e30043e98d1114b6297c07e806703ee076c060824b0f1a1a0c1a0819d048503061e9829703ee019c3ab80c1026600da060c1f700de0304121824d029e054c01540cd8d9e1f3a060c0cd018104ce099816b80e205ea060c3d3033a03040b5833a85670cec1b68ff881ff3ae473a80ff1e2901ce127824700e63c32150c24f048e01cc292429f88020a4214ec115052f1d64033429381fa0762148c28d0c9d043e2ec810e851f1b5c004428d81fa03ba11fc0fd03b5045608a823e80f30ffc03c4133861604cc19d427d87ae08ea13cc6b900c909be3ac817c84cb1cb404b425b8d4a34a2126c73103fa0d02121c0dd00ce00e412c86951fe101562e2805483231ae429d4113925e058203cc0790322044a120c0b5193108fe6a087e11a7d08f63a48f7284771adc2b04233877600ea118c68d0f5503e636f80f8845f0ea419d422b87a60804398833c829306147f48863029222020d4c3ff0fb6045406e80670576064433181a903fa1a0c12342278d46094c13740f581ea334a110c2010e620d02104c1070ff2218207bc209190d00ae07b802a843f1a2417b81f7048d086e181888084330fb40d942179a1e1f4c688421585420e741ac40e981ca0fb407442139106084642f8830841f32d40728c58841b037c01b420981a230aa102cf33001e3cc20dcc05d037107fe7cd87b51f3907be36b87ce82cf0fe41848687057600243ac81670ed21b4c36a806706d20dac0448eef005205da07ac0e518cd00ae07a802a80f3086c47f8079006d077616982df19a506e63ed8bfc8323064447f807d0375012e02590a283531b6c0b9418f8fb605ca0c3cbf502d22db20c0c30d0e2505ce55a8ab90c3505b63518c9681f30ff407c902882d70c2c01541678e621e8a0a5c3ed0c5505261508351035d04263b38108828f0f941f18cb482870c341d9413b987200ec690413199aa0394634412f91d2211a08bc3d3022d04a67f58404824b013c2214123804205ea08fc70d0c3504760378036823302ac12e4117850e0c9c1d941158fae1f6c69e411387fe1f42087c155035504263b1861a81df01740ec40cb8d4e032a075c5370a6216cc0ce84ba81d317940d940e782d217940d840d18b9a3a6a067c7530eba186a065c0b704e50316042810a81870fb4183402f88b200ba05ec62f105102ee22c910880eb178403a40ad87a612b2054c04115c5029e0c3813081470f14049406587ae019202cc3c900b100b631f802c81330f4440140978bbe310204ac3f50f4e434c3e640938b963e2a048c5cb105a3e2a047c2131e8902361dc82d90809022e2e38e9a8077172c01d40878db20372041c54d036102060d982b9021101ee16e8b4a80eb15bc7fb406b87ee0ca2033c3ff0f99019639687c080bb1b5c06e40598b9a066202bc6dd0eaa1f2202ac107102a205c7f48889087a06ca028c0791e190136360856080931b6c30d40478bce076201dc0b5033100e63aa9078806f0ffc0dd4035873a0f8c2028349054100c631c8056805f00d4311864b01223b343ff87fd202a2b6c2168573086100b6029910a800f175424a82b0800700ec03d80030062357c05d8001076206241d684b7000e0b0c163802f1ac200dc6ae841d06fa039c016804b009a356c05680591a9e354c06c850d04be2b8a01bc003006200bc6b0800100f6357c6ab80bb08ba192c01c804f1ab6048402a402f800200ec1d883ad000e0b1c37c86951eba0b0c0238003006202ec25b807b1abe355c2db818d074e16d40c7863104463dd426190a10d86354c6ad8d5d04be010422b8ae30a12142c2868d671a9e08b402581a91ab21044015872d0699001e01d8003006202ec0008007005e1bfc330803700a200e201bc22d1a9a355c6b2829709f500be0038003006200ec03d8d5f1aae02ec0008d61005e35943748647006e357420e837d01ce012c6ad8d4f08c6436a01bc5b70b0900be00180311ac2001c02380bb000212dc01d8d4d00f6357c1d684c30cce3574818806708ba192c22488a911c223646b38639012a0a0c127835d0f99001e0238003006200ec6a6807b1abe355c0008d5500ca001c6ae802f1ac2117481c402f800600c4000807b1abe011c01d8d4d1aaa01940038d5d1aae02ec7ba8d5b08ae40e2003cd55017612dc6ab80e70986356c6b2802f1ac211d4003402f8c46118c5a14007883a06340c786310cbe1bfc017803700561b0c0f08006808f00c400180bb0002003c01c403b808e01ec00180311abe02ec0008189096e00ec262847b01b200b4025804d1aba356c12f8d4f1aa6115c5e94047800600c408680ba806300c404b8046806301ac000803100920012018c09900f602040028063006201d40008ae7085e29ca018c081000a000402e8075006102060358049000101fe06586c280f7000c68f80bb024229d2035c00f0086001202cc003024202ea02ac623000212dc0c4803b01b2013412f8d53007e) (ReplayFast.packedGroup 6 0xc141f483c100ce1d244158831105e21dc40c887506ae0c940b187150e3600dc3e180df0bae348405a837c853f0a7c03543658e3634c214fc365053d0dfe1f4837e86470c8c1828bba873b1e9c36980670daa0f341fa818b1ff60bcc1d983af073a1ad41fb4365879a0bcc1d2836487ef019c387809486cb0d9460043af9ff60ecc143839d0e1e07ec30d43a587ea08321d1c7110a0a0c4a0cac19504890e7630b802906250e6e010801301a90df616b810682770f041ac813a86e33bdc46f436f90360d621b5c3db00990d2626381ba857b077416b8d0e8567175c24942a1828a0d22139c04301a9098e35b87be83ff098c44041418072176c0ff406b9eda01aa053c141014d08361c9841083ff1af439487be836f176c2b087c30d5e1af488641a987de0e24208406b80d60a7a099c71b064903de39587be80d708fc5c2805d00d503160a28bec80d72e64006806b07a2062c1f98ffb04e206a406281ff06e60efc033874901ba1b3c1678253026630fc07b83890aa230ac42d830507d2218c43b81b706ad04ce12982cf001a0f440d480c5077e04ca062cc2719d632bc0628ce7078a024e2a88211012507fe5cc806b16ae094c1df83f307a21044165818b1ff609c40d4813397fa2f8c3528243012503de34f86a50ac230da062c69f0d4a1584673408d911a0232035c06b053d02ae1298cb480d701ac11f408f857a02aa035cc0101ee023c5ab8b8506d601ac09982ff17320344418885f103202cc1e3800d018a1a045d5825301a220c442f83c701660b3c139869f04da003407e80670ec61cfc0ff831d06363afc4278f58836f058c10682a680d70fcc03540c5859e094c062826c811f0a5c07b406b85da10441d183a5011e06dc03540f7970a3db400683c701ee32bc61382cf04a602cc068883110be23f40658ceb09ae339a07bc3651eda0dac15983c7196a30ac07b82cf04a602cc418885f11fa09cc1368cf70d3e07a434482ff05421c12159cb57060a3db41598b98818b07a4062824e86db2ffc1bb8bba86d70e4c1b2c05d02650d7631c87e886230c44154c72109fd0a96154839b05490d6e31b828886b30f042e38145032d039e1f580e6869f05a42f283570a3206c2159c253078e03441f487ad05650d36319873e86934024192433f8e5e186a19cccd701ca31aa19ac023002a0352199c421083614c2195d07101450ae634b84d0853b3e5c461421d8d4e349a006cf6d0019086e30886090ed5085e7cd8f7f04d63aca0dcc3d70a55045608a82171a2506a610d8c1b016a325a055c0ab0439003607e81b907ae00340d4818903b20ffc146cffb0bbe062429d83070d2a0372006c38d001909c62ed85610d5e0c1a10dc0b31e7906e6600821b035206e40df8bca8437300400680fd03b20e3c07e81d9080e0ae20d4c00d01fa0e340ed41958d1a0282060c189125e1774542400d801a0f540c480c10bbe14ec10d83ff01ba3fec34a8306818330040ca8271051a0a4c14e80c1032a09c414680fd060206a414942e18676190419f428d832a0a32138c1951795086e1498195801a0f540c481950bbe025c1fa8ffb125e0d220cacc0117320d3c193800d07aa0fd420882cb032a06fc5b68bfd01ca086a0cacc01001a0c9c1ea83f503123fec1fa8983067204ca0b2c83f073d03b62ce87b6814b1b3c315400d801a2d5a045c41107e6074a006c00d032a0f5c17087ef0f821f0c34f85db065501560728054801b030463d833319a60b7405983c5143628640ca83d705c20c543f787c10f86332c34f85bb0bb6022c663882b1062206442f88ad00f6129408584a304e609c42d380a500b600cc213839d03d20d0419e813f061232d40fa8843101e00340768165014d0cce0ca83d705c21fbc3e0823b0d3e2e64195c34f078a02cc1678253069a090e108827284370fb40c283f507961eb41e38253019a1e9c42d86cf044e0a9c0f4886504860cf20cacb5701fa076c60080c117320d6419983cb05c20cac059825304360c240ca432b86560d64060833480ef01dc0ba4195878a0cf419f81e9027e0652195c32b052e0a7a195cb9906b20f2c170834f1802086e12980b3078a030419981830f5a0344415883110be09b447e81e919ee0cf41f4821a832b0cac0ca433586b6327a170c23f01fa0cd417083cb07ea3fec4c18348866b0a7c1ac8335188630fc4d8818b07960fcc7fd83390cd10cd6600829f17320d6419a80b304a6030419980d11062217c47e8bfc866b03041f9818b1946327c060835d13ee0f2c7fd833506b50d76398835b8fa632821acc29f07e607ba1a7c0c1170903361f68863019a0a9a1a6c3c5011604ea1a4c2c50f4d0ce639883358e460122199c2d7059e327a195c21104d90ca61fa8410864f0fd40f742b3830620ca060c0c1064e177c0c482b307a603f419486b103b20ffc7fd83068653030429d8327856608fa18fc74b061b13e4041c5e501050b1636d82c48617025c0ed430780ce0374331811285c70f4c19c828303550ace1e982f3071a03f420881f7071a0bcc1e983a907560fcc15942c98e5a025c0e942c78f9e1f3436d8108858b1b7476342c187a61cdc35f87c0857f0f2401d429187923fca060c2910182101c06082bf07e60eac1d483d301fa0b02161c5030ea21c8c0c042c183ee0aca15fc40901833db4060429f81fa))) (q (q (ReplayFast.packedGroup 6 0x7240288bab07ea0dcc20883cd07a20ebc5fe80bb16da2e641f68bbb18022e14182825305a203d45ab4051975602f40e182fd07ea1f343d386dd0db63db45fe811300a2053c1e88b5717760c144bf898317fe05842eb80ed17d9014617e874907ea0e4c47b8345074a02a41e68f6301560b4464380511899044e5fe81a907a23004137877681eb0f043d685cd0d4622043858903063a06ca076c71b027503ae7f48877110206bc14c8354817b01345764069831201a205dc26f029d02ae6578c53196a0efc6664051860a0d3c64d404d80a20b2c02681891eda07743d383cf07ea04e436d86dd1ff61f345ff806917fa0b5c3e98cd680a310ac14983f500a21f32054c1871775014602683cf03120fd47fd87a70cc61b6c02880698bbe044a028c42b01563db407a842b015602ec02683cf03520fd4208838d1eda2ffc3d386db0cc61b3c05e825f06e6062407e80a901da14f43b0813101d63c6c19c8051099e01dc04481a51f1e3ea47b4861d03f60ecc03486591f063b8c2268e79114600cc1b841318f4e01340c485d9097e0ac2076c749085601340c4876b0e1e0ecc128814b01da33b463483bf1a6502a60c4870902621b347a5834d02a613f428485d90b7213242668f171e263c447788459015102f602683cf07ea06247fd80bd0bbe025c29d87090c72064a05ec0bb07ea01341e78411071a06a405580bc81db2ff43e9815119f102f61fa804d079e1044215818901fa3db418787a70d9e03b405e86cd01d603d478d40bd9eda10ac026818901ea198c05e8f1b0ef61df478b8f1521223b6c0d38f190c623ffa0d3c7b5043a33e40038186817b3ddc1ae8007043a3c6205dc0bd01760fd43e6804d0312177c29d80970c720f741fa8ffb0e12064e4978094817702ac08a80bb02db0fd43e640bb9eda02ea0a9c6410e7d05466778d35103e31aa098c7090e7e17fc7bb40eb81d60d9467740eb8e320c8a05dc42b01fa0764207804d079e0fd41798153015610ac00680bb0f4e1b3c076815101d61da40b681310b121b340c9836d17fa1f4c67741939e4a1dec79440eb815610ac36780ed02a203ac0b6c6851eaa12241894151885603d2075c42b0d9e03b402681890262165c2ec892f0cc63fec36d80eb023e186c24c870f0be503ae02681310b2e17640c480eb0efe1e1c7a4835d0a36069c3208f470b723b5477c84950636096c67540eb9e4a1dec794835d0a363c9c2dc86ed092a05b469f40bb809a0f3c1fa800d05e6054c055842b01fa03ac3d386cf0cc603b40c980bb041e23cc07a8312817706242a9859b0bb216e434c849904ba0ecc1fb8151017606aa0c9c76b214a0bb2075c04d079e0fd400681891ff610ac07e87690ece1d8c2cc87a70d9e064c07682ed0d1e1804075431386261dfc3c48f4286273c8c3be8f2881d7062427b84bf0bba16e408f8507086e18cc31880ea85db1664107c42b01ea04c60988f250f0a3c8a098c7891e7d03b609880ec82a710ac07e815303b106961c4838d0625022609980890c35054e26387a681db34f46768ca118d233546a083ed01d904f60378153014102ae07e842b015601340ec8139879e0e9209ac139076502ae05580bd81fa10ac0ec4077867201da055c2f305da09bc21787a7003600a401080fd009a062421583cf07ea0e4c006830f11ee05e47fd876d0db61f3447f825d00720ecc3418bfd027a04d4055820f030e02ec0d585df0bba2db4364825b01ca3aa463d80b7198d02ee009802103120692055c179017610b405e80ab190d10be1fa87cd01fa01340c4842b079e0bcc17683f507260034137830f11ee3fec3b6874f07ee0ecc1288bfd0f4e1a6c12e8019004a23fc0248683085a2db40728b98885b1b3c0bc80bb029602f621686ed030e3b9c05f86390c7a10a476f8eeb1dae3b8418e80bc829731646798cb5029603a205dcefd1dba3c9403486ed1e4e02fc2148f1f01763c82216cf0506963b92187c3f506721e9c3e6808f1e55064e010830f032509361c8824c885701340df864f051b0ffc0c483dd05190d861ff829711ee05ea09cc36102710ce6010801b01f5047e497811f0b7103d607a83388113022401280fa8853130c3d344278d7e108e39487c084e3062c7fd8270827304e41fbc70f06250efe182834f87d60d3a1d7c183030a30321cec5d70a610d5e0728080864b1c5409d43238e2e33a20bbc75f02ed0c66182813a860f0f4415942bd876e0c9212dc16d04b6328a153c7510a06158a150c5d90561089e12983bf103906ce1e187b6829b163c80340ed8d46094c1e387ad030a0534153886510d22174482883f044e06cc18c80ec843b05b46948ca30d4a34fa0b6c21d0d4205b210ec21d193d0a7e1ed892682530dd4094423f87b60eca0eec1dd057a32ea09dc3c105420d62099c023003a03ea035c3ff03163fec18387c4809b08fc7b680fd03a60a7c035804d16ad03162ad8348809b00345d583cd07ea0bcc2088373035201e410683af0bae013400680fd078204ec062882f10ea0c8c1ab8cd5196a332c182813286470f041e683f505e610441b981a9041a0ebc2eb8067009a1ae41ce87c104ae1c5438483230e8607a4340828904e609221abc3af0bae0f3417980c5009a04ec1fa841106e606a41068bbb17fe0d5c5fe43af879a0fd40c58ffb0fce0c1e358830686af) (ReplayFast.packedGroup 6 0x30437f87030df61a240f9873f06ca2b5c3f187a714e107ce1018ad70fba07cc53542038faa1f8c53881f3871a0f2c19441a18d121f740d082ff049e181400b8449074a0f2c10141a18eae2962079c393132a1f744b340c1883a106c187400788b211543068605083a106c060800706263a44347878d01e6068411a81f315a21f740b68a6483e71f943ec816d14e1068674c841d1d16184c30286c308823a4c0d085471cca00a400f806704de05fa079c007083610741898e910182181430684550d1e1e34230892f0f721ef40b680670869001e060800708b2107422a860d0c0a115c2318e8d0d1e1e34079872b08820412079c41d0182183422a800708ae118c74686050d1e1e3422c80f303e62624112c7d901362aca0f9c41d0842158c55440f38aea260a060c00708b2184c3068605083a185c079853d0182115c2ba810502e60ccc0af8a850d862b143508e8e8183116406081f306662a7454c82250fb22a92112c461083e10842ed85b883e7030422a86050c1a106c20e83131d221a3c00384590c2613dc0f9815f153a2a6411487e50d8e112452a41f38c2618143618e931d2e07cc3da8ad083e73a4c1b28a910d4a280c17a86f11ce9057e20d84210739030674b80070a1e397c212850908b200a400b81f3150a13640608935001a057a0f9ce97000e143c72f850908c207cc112892f096613642ee84b51d260d944df8e5915a2251405987e50de2280c53882f31ce90896302860d08aa106c20e83131d221a3c00386130d8608a20f9c029002e025c0ac40f3800e11640f98461044a03cc5548aad152a1094540892f0bb611d2079c1f30836107418980f31d2108d626c846a81e71814306845501e508a674b86050052005c1b28229012e01943e0815f056e397c735850f064228aa114caa5084a2a42112c6050c1a11540f9841b083a0c4c748868f0c26108419985310bae1b0c749809b034107ce00384590c26181420e841b0842115c0f98105066614c42eb86c303423a3a0f9c41d000e115c302860d08aa118c74680f381361a3a003c4590836107422a860d0c0a356c7408e8308ba3a143478007072639ec0798e71045208d417e8e6d075e13dc0368659044a0ccc082853d089a24bc45184b3096a3bdc74381f31cad04160828aa90ae22a62112c45508361074740865900da1814306845d1d0a1a3c3c6846b1d1215d4112865681e7001c302860d08aa106c741841d1d021174742868f08b203cc3c68e890a8211045548105155a0c1c23ac7d91565110620e84210ac503ce20d8e8308b203cc2bd898283432a0455686a1156503ce302860d08aa106c741841d1d021174742868f08b203cc54c809b020903ce00384550c0a183420d8e83083a3a0422e8e850d1e11643098029002e108418383330a6e14c436184f703423a1c09081571cae11041348954800f106c0038e710c0a183422c86130c2e11d40b98a5f08d60b6c16a89f701e6287223ac41b08aa18143068e83083a3a0422e8e850d1e11ce2ba846f0fca2622003c4550c0a183420d8e83083a3a0422e8e850d1e356c22c812b09ee11ac2ba857b000e1f94237c09b14b1001e5568007153911ae026893488b3106c235846f08ae117c6ad845888e33a042318e8c88df10742378d5d08b111be20d841d09561162235c46108b3107c210845888c3107420d84ab1abd11662f685b888a30a54225c8f10aa911261e682f30749111619682be88830bd40fb828881371074210809a865b02d419643338baa0cca21dc935001a28ba1fbc6050c2e1cfc1fb8a7b14ee1f5453c43f7810a107420d846507623f4c1fb877f15ad10e63cd873e886f17fc30486c6868b224482141f18c52239c77b86a903e21ecc18a873e82070d1408144358f8a14ec2e881d48867099c46f442fa07e400c2174431a02617a2217c781109910b623390c8807f235c01f442b8cb6199c12444278c9a19da075c3e7076e0c1420280eb11190fee1eb85d10a5501c6038907487ef3f3c3da8fd287633ecc7d784651cf90ebe73384571cd10e2622d8f8686e30eac208436d9f921ed47e243659d261ed474b435d87a21f021aac5d303550a4614890710361050607b80670d5e05021a2c34508ce11847cf4167870e059a10fc391043d00be030802e869b0f6c21342198762000c34f83a7051502461e28090820b15d42bd8a948203039410c40ff81fe040472e81051d39049625c8124868b3e8c22d8fa6861f3a0c1878e90820739dc73884591ce5040608081031cb10cfe010801301ad0a1e0f082868673177c3e3410f87aa043a191c5c3169504be09786a885db0bb47e1845b1f990a1e0f2828686270bb4741830f88b23a2a176c46108ce3ee214cc5bf0b7a33ea149c69f000509c65e3856f1791097e5f9856f17f5096e0f090c683bb07840ee421d887e005430d420f8a460fea0eec1e30489049631d8124836720dc0d84193832615dc2be8bea834f0c24881419397f215bc5f84187818e07620a9cbc70afa2f3a0a8c5e10a91048e00c8122829f16b4389414b86b241c407340eb87da0614075413b8e420cfa09ac3ff04e103de2eb80f68263015c09886af089d04c60db814107421f32049c0b90d4a024a089c40d08163d8a07ac18b026a06ea05dc6390d8d01f603e85648157175c2d087c280a33db405e82fd0386)) (q (ReplayFast.packedGroup 6 0x14ec04b81b301750c762d3854a862717443e681610f9d07c62e3814503e10c3e36e86db04190a7e3e185b10f9a3fec01c405f8c46017c21690b3084d06ce1ed829f069a1f14358820c82c3198c3e2869502c1069e15980f707420aec3e586d5056d05062f181b30bd104960d3876a809f013c09284430c7e1f1a003c00702810876003821c8157001c0554131800e04c209dc007027506de00381b6858b001c1624049800e0122015c00700550b1e00382c68213001c0844039800e00e2018c0070061033e00380ce812b001c04a42ed800e3d32173c0071ef50ade0038ece852b001c7634271800e11b2116c0071e0d089600385a0841f001c2544161800e0582106c0070c3504be1e58224818f1d5c3e4406180c2117c2c1409b84e22f2a00fc8b71161001e00f822d000e17ac4f0892e807f031c142403387a20832014c5df0e5605740d54025879604ba00fc025003e00fc4c1809b0052083c0198ad0841f1f643ea8aca81e7178c2f4401f841e137c4c4820f052a007c4c18029056e166c0798032852b138c107c2b70bde260c014829507ea0adc4c48983005200cc3e681d3031603cc062859680671f643ef8ad6803f007c01940f3883e106c210851d041e03ca049c3c501250ade003822d845a260a14ac29514ca1f7c53542958fca1f8c565422d805200941164029804a00a400f82e707fe0a542dd82b706c206ec0e181bf01be2624488894b00f611244aa42b785ce0ffc47b82e7052e009417383ff0052007c0bd81bb0bce03c40ed809b056d0b9e01282ed13121f944b342b7856e1f64173422f879608ba176c95102da1d24012826f07ea23dc4c4897d12c2039c0b4883b0fea01d44bb83070fb22652173c7e514e10ade56887dd14c90ab645688d2852b062c497424f87fe23da012c4e5004903ee7f480e6804b107400f841f004a1b5c268805d1eda03ea11ac8370bd108be1c78410845b26243ef898e82cb37040b2422987da0d5a112c22f0821088e35b853a8407109475241f587b61ae43e041f390e610120f8c35909961452064c0c9021d06861fa88f682ff177c090815f87ba06aa097c3830da104162ed81b881e7175c29c40c1860a0ddc3a5834e813706242ef892e80db0e440fb8340807f06242e9892e800f136c0034033825604840024007800e25b200bc7450f55001e00f801708aa41d4060841b083a001c036809b0dc21bfc38186fb020a00cc0bf8223007e116c0308f931f8a3f1c32c8450807f1b8420e8f951f9e3f4402f82950ca6112a019c41b083a001c036809b0e06041434486fb0dfe1b84060845908aa00cc01f822d02be100c0d080f308b618bc7e78fd103ea099c3488847025e21bc3d982e707ee07cc00640f388361074003806d007e08b40af81a101361c0c082840300661a2437d86ff0dc2030422c86050c2e3f147e3862904ce1a440fa8847109223a443782ad0d520b9c3d9836d01fa1cfc21d8203070100fe003803308361074036809b0e06041437d86ff018200fc22d80611f263f140798fc6807f107420d8fb91f2a3f3c7e8805f04ce00fc2aa41a1862a106c20e800700da026c38181050d121bec37f86e10182116422a837308060c7418d81a108b60fdc7e78fd10f661a4409741a18c0a185c20d8fc91eb63f143a1852d0e7e099c3f387c507b6279a0bfc0c1000e107420d83891f1104160608007083a106c7d0845b1f49026e302841b083a001c036860d08aa1a3c13789610c0a106c20e800700da183422a868f01360414014801f068e07c40bf81a112fa05a44a841f187ea00a400f822901b9041620e841b020a1814003806d0c1a11543478029003e26243f2846f013609bc0f8822501ba0ffc114c17b06910896014801f02fe27240b481a083e328e43f28a4683430304003841d08363dc422d8f6e82bf0304003841d08363ecc22d8fb0820b11644c140c1800e106c20e806d08aa181430680c10d1e11644c185750af611cc4c48977060e0892060c00708ca117c20d841d00da1bfc38186fb1f7a3e7c7df80c10762107420d822d04723e447c2805f006603ce3148267093a1552060c0c108b21e240798235157d03ce20e841b000e1a2403640c188361074003845f00da1bfc22c80f307621e2434480c081e7001c22f8465083a106c03686fb1f7e1c0c7cf86ff0dc2116421080f302be1e542b1810481e7106c22f841d08ca3ef434886050c2e030411682390efa3e447c28fc100be099c0f888510aa901b6176845f08d211947dd4007800e1164079822900da068437f80c10afe260a060c41f08422afc2bd8aa10bae1f141d385b880db03cc3d9841d0836001c3708605002e00947418e8b01821bfc38186fb0a763a4c73a8e950ca21a441278e7f080604bc7358223056e39bc11d829500da0d1484a88e501fa1aac06a8e58825f189c0208267025e10ca127c69108363a0c313841d1d1608b411c8e6f1cd60d1413388e50d5108a600382290d120302114c0070d12068620e841b08e2115c22e8e8482bf1cac0af40f3800e11640798ac504522afc04d81a10dae2aa420e8029003e106c06e8009139e29040bf81691cc6115c730422988b203cc56280070fae0c9c52f41a181821bfc1b2878d1ee503ce00382290aea15fc11a868901e61ea40d08994846b2b5c3ee832714d508a600386050c2e) (ReplayFast.packedGroup 6 0xa61ee802883ff00144b1819f02ae072c1fb898a82af055c0ff898a863f0b3420241ff800a05dc38a836707220e2c0ff872b12c625644ae8947063225ca0ffc15706ce00144c5839100aa0f7c0ae81d482af00140ab844112c505760c5843882af109c0ab83f903de107a0abc157084e07fc0bb8367000a10740ae8739129a25744bc897304c705a418f415d8eda0e520abc42703fe1db40cf817706ce0dcc00281d502ae0e14198841d086a1a7c0018ffb0fc2254c4a3898507fa08ec20541578c0e005401386190e86055c0ae41ff833e062c3b6817706ce001421c83ff06621f341ca835f01e303c40dd419f833e24320bbc19f04c607fc0bb890c83ff07fc3f1842683ff07fc4c5441d87ce0f8c4e14263884e07fc0cf836706e6262c4a9894d121a0f9c3f187d70fc225fc4c88985039617441318823128e102e4b78957059a02420aec58702b907fe0028963000a0d9c1c8805503fe075404b897f06431f744c841ff86ce07fc0f1801d004e07841b08067006e1e54185c111049107fe1b3839100aa067c002892303b624cc04b87dd1281067e002896301fa0d9c1978005072201540ec819f0f22019a0cfc19f01fa0d9c1978005072201540ec81db071610741b9830b0e8e10e40d1897f081601740ff8a430fb6292a0ffc6150c0e1b1400280fd02b207841f18305080a22340ff832088171f7451a43218fba28020ffc421085a0c846eb8dd31d5607fc7c0419f81fa10741b3832f000a0e4402a81d903b6067c21c430b81fa0d9c197800507220154185432f86ce102c213843f000a03f419781d113160cdc04b84418fae2642197c32f01fa107421c443f931603f421f840b07ae109c00a80230882177c0d580d707ae1f8411d8984888303f420e80050872074221fc99113161f5c213443b88762b4c3f08acc88771f5c3ed8ac688730ffc7fd440b88160d9c002839487630ec455d87d7158110ce3f187e5158d102e2058427800a258a205c98b084e102a210c4211f5510b67a88ea304d63d5a213c05d083f1f844c2440b800a03f40e883f906d21f843eb81ef15990d9e1b381dd041612344b44147880a1f8c0a3415f8bbe057a1b3c36703b90fde3f1897e86cf005400e845520e905661b38159122e0b6c49b43679246298416e89e280530054013802884d31f645304267891a1a3a002c3f50009085e1c9819481b728044f987d913f1001600a81e5003a079c011821707a20da41d98003000a1a7c2b080da842f085c1b381e5003a079c2058266842f254c1b3821703ca00740f38267876606242138004842f0f3c1e58367083e109c10b820b0d120fda10bc6070c32078439f842104d2085c133842d1d59085e34f81e1085a085a134c1e104d609a47bf842d8f6a1dfc5694421884209ac1348f82884f0054011811b01a5108675782671d7d0d9e210841f0c0e078c0f2861903ce07841d98411072609241c6843906ce07847068de704ce254a20fc0031ff6107c21083cb0816109c4c88433085a25fa219c1cf121910b6105842d0faa24f2216c60f0c0e027c0f7868e884f2644105868900aa25fc3ec8984883f000c7fd8421002a03f400e840b083e082a210c40b03b9107e24680a0883b005400e80230312034c002429383ca079c1e6828705260eca1f9c6c107b60a1a17dc3f307a23fea005c3cd002a07940f0802305f6002c143415985b20b7c4fc405582b2015410ec7db09c2261202ac055132105660ac839312c5056610e8195083a10342048158883b01544c8841d12c6087420f84210fb624da210c2cb06a5107e16582d305be082c3448f6d143d107620e820312c510764b1821d121a256420e841f129a07044a3441f87860f9c137895d06ea10144468fe901ce238c4bc441d92b209bc411841d07c60f94502441d878609bc20e881b111e10141ba895c883b0afc274896e832b078c00a801d03c20654105441b89aa293a1a5c2d301d508760e780551322258c27a82038fb626120aec5cf0c2a183c303861909fa14cc27584f1043901562f7820306d2392c29d83dd0ba20054013815d0382072c0e681ab069625cc4b1894d015e1a7c1f0890d130a0b7c26a896f00aa3db44ab434b802a008c175823b01ad080e4ac8015004e055c1a5894712e60d2c2718403028a2434303801509aa136c221896f12d202d4101434b8836181c00a872b069614dc277843e883703dc39584af0a6d100e00a802301a60dac19a43538d12082a1a5c6150c0e0acc07b83db0d8d0c6e26a86c682ef07144bf415982b23fea0bac3f50765056600a8027031205640ab840312b2009c00e818b02ee05d40f1831b1bda370c1a98e1d129a05a43ab89788637078c0f0841b063636f41a58dd0883736ac1a58da6880725740bbc3ad0316078c00e802703ce05da0acc015004e079c0f0833d06761ccc0ac436983120f747fd43679316256438c899082ef0d9c0bb836887ef26143518990877f0ec453687d514cd0ec63ee87e315a50ebe3aa874f056e03da1cec375077d0e2635687cf07420eac3e285af0d390e063b287c886330dd418c40198032003c06a436d82d20ddc3a583eb1fdd0c7e2b9831e86530f94194436582c21f321abc74901050d3e3b2876104190d1e2618568868b178c08042438166090c13b43338eae1c7c18787c886533db465b40bb8bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x1401c407f800a033a02ac0050129012e00282ec807f00141734029800a0ada013c0050529008e0028270803b00141124015800a083a005c20d000b05d4002800b004600a400a82e502e500560058385000b002c011802903ca078400e8005004e0a141ed801506a6036a00ac1e5004600a40138015003a00140f0828507b6002c0f1803f04920444044403f8d12082a013c01d000a0054005810d0111001601181e303c200141c9811b0489007600a800b0046085c0ed40158016008c01481e503c20f6401f8015042e05740ec4015802a002c00e81bf0709007601181e103ca00a401f800b02ea076200ac02303c20794014803f001602641728933127a1f7c49b400b804600a40f281e10016026417283db050a007400a81cb04050056011802900160fcc0f081e507b60a1419a832105ca027c00a82870d3e000c0f3823f003a0dcc1f080af12c604ac19885cb0776066200ec1cd039e100a005c023005200740ca81cd0015007601181e303c2007412280270096063a013c1e303c2008c00e82450052055c1c683d300fe034a00ec023004e046c00e815701a6012e2038292804f008c01481e5000a3fe40c7401d803a008c307860703c607841338246803b008c01486150c0e079401381e703c201540ee801d0159005601180290c2a181c0f181e5004e079c0f08159002a0c8402a81dd015a087c00ecfe7033e3fe4399804b0d85005600a8159004600a40f181e503c2007401f81d50426036c04486890615084e1ed815c84070bac491401d802a008c01481db0762076200ac1590046078c00a801d03c200141c98247048a1a34413415982b205d60118029079a0a1c34f800302e9056601180290406026417283db02e60a1c34f80031ff60ff40ac81cb065e248a0acc0230052080c1ed82e503c20794142812102b1080e1c2819582ae258a069c9230132008c069820b0329063e02a80d28017073c0054005804607940f0909b0009022600e8027011207520bbc3b7063505ce0b98a6114b61f7c53341738866185430786070c3205cc3f08aba8257293c54387e11515036e30a860f0c0e186406d40238256008a06dc0db14b6063c56040ef8172084c05140239eda008a044c361006d008e0118089072e258c101899081b7036c3ee826881b729b43f28acc80470bcc01140d38876298453687d314cd022617b802381de10341d783970c2a183c30380150c32008c1df817502ba034c04487a707be036c4ee86d70d8a287c351800081b703bc20681750f4e186430386150c1e0574044801500460efc06983af072e0b2c13589c1133603946b5817705fe135406d426b87be185430381e107ee265c0728d8f1ad609ac36b86c500010fde12980d1016620c46b5885f01ca23f436b89d087bf288c50089bb13ae02cc0728d6a81df0c0427080ee875f0e5c4a083af0602248c3ee84e112650ebe204840d0f9e1b5c1d743cf860a20721dfc189079e05d21d8c3d902b90ebe49b83971282185430382f30d8a245c351800102e90bae49b809905d50e5e04c890c870b0efc1d88a5a86d317640eb43398b8e051428a417b87ba0ce2096c4650259003e009800f02f5069e1d781a684c70fac131414987d2052210ac3e9042900d61cb803481970f1c065406b87b601aa163c3f9058d0d9e1a787cc86cb0f441fa835f86ca1e9a19bc74902d90b961ed82e482eb07940f38174865f247416982d5126d00fe1ec803e80ff185430381e503c20a1403f82868417082c1978a6d0fa61f6453381dd14b50cbe21d87db0fca0e4402a8ac08417185430786070c322b3453087dd087605cc0eec39100a9027e30786070416077404f868e85270a4c002431b87ce04a407342fb8e2a0c62175c7e50fc224cc190893c857b0dd418282bc85cb1ae414341ff86ea02420ccc82d0331068e05a81fe8133068c1ed815d01fa026417283f503b10b960d183db02ba026407e82fa843b16cc2648562834703f400a8023043a035c06981a3096e158210ec09901fa087417282eb02b90b9604c80fd03b2087604c80fd043a0b9420482fb86d2074a175c3dd03b5030e2f180c282670f0401d4099813204cc175853b06421c04197413386be04ca12dc337072904ce04c81cd12c502661b3809913520c6c1908a6701fa100c27082fb03c217bc099825b0512109a18dc0b3016a278c1b58a4e84b707940f08eb90efa3afc3dd8285084d04ce27083210c1e181c09984db0d1d04ce2f783670642026453389a909c2298407e84030ba204cc3e283db13c602cc12d86a50835096e76187851d8104ce2f784e104b60f6c099425b8c2a181c18d413386ce0c8404c8a671352138407e840309aa03f430a86070d8e293c17480b5140e05744e2813301ca3a743c28e9e8133138407e840305ca0e14190860f0c0e005400e809909ce1a3c050825a870b103c172436786be100407e805d03a10d7e190841f13150cee0728241848208ca198c9b30fc226da0acc01500460b2c17d815907e6035204cc6150c0e026417986c686430fec02a42fb83ca078416582e502b20f6c14242e583ca07841e88285000908760c582fa83ff0d1407282e4832f0eec2e58196833f079c0f083d3067505de05980b513d9055e10e89908053078c0f0836702ee067c0ab81cb03fe0e443cd8249023600a44bf8321084d) (ReplayFast.packedGroup 6 0x2a4c0ac8a2c847706e403283d70e5a16b435986ad053e00e41d487130f921b54014419f92f6051c07e81470bc203cc2e1819f028e106420a88bb047a05420acc14701e60d640a2882f116e05620f2c0b903ca028a002c1470fca08ec00289868477051c3ee899283cb079441842238eb61d44005415d82ba22e441a83588427140c0c040ed860a0ddc076420d8da60e22102c6bf0f8d057607984130832051428b40f382ba03cc4c0418f809606ea0bfc16901ce1de42a740f381e6252207ec18f12e903ce07980fd040a05fc106409f87ba031c04f803f0d2a02ea0bfc01303c1035e534857d14a50086319863102f5004e2ef8189019e025c29d8057021a1c7c3948157021216e42838021002604dc0af817f01ad0836551857d0ade2b5455882230449081610280fd1c96264a102c0fd01e6264c4c68577042625ea015c3ff005507864ba857d1319063e2b7897a81fb07843ee85e30f5a17040c2818f10721f6407e890f0392259207ec1ad02ba03f41a281d9064e3db451041e783ce2abc2be8a9283cf15dc2b78a9e833f233c2f44159882610642de8512828f05744c040f39292067c0ae80f302b2079c5618aa702ba177c0988a5d157a051c3f08ab6828f05742ef813114ba0f742098419047606441348823041a27d404b8769152e286c1dc8715147e0b34288837911721fec0a341e7929203cc0ac824503ce2b542ef813114d21f941028ac884271764098826903b9079e3ef87e301e605640f3821314dd079e12280f31292177c29d8097026218e40f381dc84d314ec04b86ad003a099e36a8380848f13242b54245833e03cc0ac8ab1155e09143f18a56848b252411fc5df026105660ac87dd0fb21f54564832714d105660ae8abd02b21f5c52e415982ba1f4c1938ab681e725240cf815d01e60564112823f154e068452e423f847e295c19387d9155508fe0d087d911c6298a112cab1034229ba0acc15d02b22b0c558822391c61f94567415982ba05643ee8aa682b31f6c0ae87dd11c62ada079c3dd02b205740798223154e29fc11d822481e70f74159815902ba08fc07985bd041a04ec52e40f3812e14ec31c8109012e1c5420c841307ba0acc11f8511116a2344146815d01e62a9a111c097044614ea11fca7d0276294a079c0f3139905661ee84130832105c24d853b012e0acc34f8715041a088c0ac8a92844b1f9455542238c72042210bc6d5018d08360ae820d152e17145414213864e2b3a106c5bd0b7e29f20eec1dd0fca1f8c56441dd94c61f7c534419f82ba26044a4819f0b7a16fc2e0897512e2264c1ee815d13020acc111898d0fbe261a0cfc15d1302178420c8415082e067c3a48151117a07744c987ad110a06140f0c94f0fba06fc4b241dd87ba05744c084150832067c3a48151118221ec45e88b508260a3429d8097129e1c54384851112ea0acc3f7898d12b61f7c1b6898712be1d9c014419f83ba264c0ae89810bc2106420a828d129e1f341fc819f12bd07760ae89810fb23dcc4c3405384762b22027c5d7026100b61ee85df009e057c029802d088618ec0bd401f8826106420b801e836715c4289415d82ba25940e68015038e073c0d981e113b224542e68225042d06ce00a8993036625ec3d6818502da1d2426d8419082a105c2f2896b129217342d5818f108222f4073854912be09bc106401f8b8a128400f8512836705744b28213093600540d081cf039a06cc11f81dd13261f4c11289b8847f005424d81b3064e2b3c49c89b5044b104c20b8444843f092c207824883bb05740ee894303421f4c49f41b3836626f42e58a8e842f13544e5415d82ba084e26a8970841f0d8c81e8354841b15e44c6415d82ba13844c3420b882610547e0877b1f75081604b853b0c72079e356811b1ee505763ed899304161f840f381ad0dc2126c26d801b1319056624f801f0a21006e1ee82030a76025c31c85d30312392c02b871f02ba042408681570b72141c00d813708a606ac0bf820502b1082e0f3849b0415079e0f3894f036e0714487420b8fb61f841058a8f135a2a342e883fb04de28a451e8375060a083453f88f707420acc3e1832514f908360bb839d05aa1d241578a1484171f8410589930fc217440db84e3127e3db402b891f021a024c48c420b87ce26f44dc85d107f609bc4d289a7076e0dd4271891305be3db402b840513460434447899d10ba02dc352855084130eb41d380da84070ff406d41f18e3607c20f3c94f038225220f2c8ad094d078e36b89d283c3071c0e6899883bb005449241b78826105c11985cb065906ce2e685c91359069e20c8415033f05a42a588c11082039a0ccc3f901b504b61e58ef480b70b7405985cb0d4a028c5a58ec510622064456810b0946016c0968ec0832b07dc039418f882e1064442417586f20ddc5d14173975e0dd45e74161816e094c1678209019504ee1fa83d10bb604ea0aec00b0d8e1b0c38f852082b31a5415c41578c721a5c0054005800a069a09dc00506bd04c60028364825700141b3411f800a0c3a08dc005069d04460028160821b00140d940bb800a02ea084c0050665036e0028312800f001400340d3800a047a055c005015501a60028068819f001409840ad800a04ea04fc005036d026600282c480930014024402b800a00aa04ac005058d022600281088073)) (q (ReplayFast.packedGroup 6 0x3147da42718fba1f943f182711a8605ee0bd80970a760e043588026852b3db43ab88f7018e0ea414a8055869a01540554295988a336c6968c6f05a6068a149c293008d04a63b48f6d00ae23dc0638bbd07c21b6c05d8cdb19e231bc1698345076e04a2149c7dd0fca1f8c2f381db049e0a346a1411f81ba019c3b0811e850f32f41a28c5a84eb34542be8d0284e30b0c3ab87c90f9a08ae115811e84d7010c78541ef87b616b428187c303de1f12134c6b901ed08161ed87290409095612781d884270b4c16f8b9a82f7177c1ec80990dba05ec0f18111042505ce12a8173176509560b98bbf06f62e82122c24519c6346438e8d04848b341c672871719bd05d62ef875b021905ce0ba8172845b0954174828484570ea41c8822a809705c4025822d1ef908962f384f683df1afc3a141eb95fa1f7c57f419f833e2d043ef8b3e833f1f643ea8b3c8287050c63887df18dd050e3ec87d518d902360a1808c833b0bcc1c6808a811b2fdc04681598fbe2fe2046c07b069a0234017414985de16740834143864e00ba07fc07b047e00ba046c3f5009100be01784e1033d00be01784d5033d01c61ed82b2805f3db45fb8be103de00bc5758149179201c43f08c3d19a20cec6324071979201ec0cf85d10fc230f4668809300d63272017c1ef005e2f240ce807b033e0fec575814903de174413780ab060203640a18d7700e2023460e8cad18f207fc659408d83d603941208c2518320234614407182b2302a017c07b033e2bac0a485d101ba0ffc035826f00920c0406c81430e521a0c87f8ebb09b60d242f784c3098e02fc007807101fe3adc75a802f1ca907be03d8bc900261f845fc401387ba0acc00940398dae07bc7b9805707120e843a780390052108a105c34d007107b62df857b084a17a415684a283d70eec1db8c24800b07ac0f6800483d30ffc07941e78bbe02aa0f2c7df1a15078e35f86b10015067e0ec819f03b5078668487e31a6d067e146807a8293052465c82df199d052616982d71a11023612980e507ca0dd40a4808c800b067c0024143828602dc05a8c18828732540598c34819b1f64026407b80f62fea01dc815102e033440d8399007501ee0a1807b0fb613845fb41dd84a6052442d41a78d121e8a002c0050bf9067e00287f0833b0f9c1f28c5080f73db45e4832702862f245fb807b0fa62fe203dcbf715d62e5c0e68b550b9a071c5b580e500f611245c1417f816a041a0accc5118c6024c62540cb859e094c065410781ca041c40a88171fd2222421e81008287050c575815900ba01320aec7dd1791050e0ae814302b201740a8415d82b2050c686805d0fca34e20a8c7d90fba34220a1c15117e904960a1812482b307640a88aeb064e01320a8c327029f2fec3ec8bf6825f07dc7fc819d025d051e34f80ee81fb07a413a40f3869a01263e6874f009102ae02b810c803f13f42eb87bf0f8a1cd41d083a702561a643e74005803e0fd40ae815901fa03cc0028147029e27542f1811f0c161844055812b03ce2abc0d38a49011205f20a7c01f07ea05740ac80fd01e60014033804f0e92053c0a881b7155d05460a385e102a105760a387df02b203cc00f83f502fe019c3a486db0256067c2f0815c82ff05fc0a387df03c605620bfc01f07ea0564079817f036f1b6c095417f828e1f7c0ac817f033f1b5c555417f828e178c2bb81a701e602544af415d828e15dc0a841598f4e007a0a7c00503c2051a079c01f0bfe180407980fd01570f4405540f3828e0564079857d0fbe007c1938a9a81e7051c30085ff003e001407985c30826105c07e83d101562a7c0a7835d0d3e1afc35e89ff03ca2a320a7c0f3028e170c38a802702ba28ca07ec0fd029d056607e8005131a053c00f815906ba18c431d842904150566300814f0bfe007c1e880ab028e1f7c54d802702b228c20a7c147029e1f543ef8ace829f00140a38ad50fb22b2207ec327003d035e359835c803f007c002814703de0772029c5d7003a1efa00fc005028e077437083a1003e1f8c3ee8ad500a62a3400281470fc603cc0db84e5127d007e1d683a1000a051c0ee8a690faa29bc1ff83fd138e282400f80d70aee175c52b87c30f8a0ac436b87250702055a00fc0f3028e178c2e185e9119e3fa41a284e512490016002814701e605fc3ec801f0a7a068447b80c70eae08941d483fd1412015c0678a51012627941a6810d00ab04240a7811e803f051c0bf87d9000a03cc4b283f5033e08941838a9301fa09140dc8065071e1cb415d85db00aa18f453f834d068227c409f80b9003d03f6002817f028e1f644b2819f01fa08920cfc00502fe051c3ec8965033e264c07ec30701f9067e4b2819f066e054607981470b86106420a843102a1067e0a380f30bc2178c112819f139a295c1ff813b0fd63db40248a7f142e0d3404989f0833f068412789c682ff261c0cf800500ba238c1938f7314ae271c3a481470bc2106420a817e833f09bc0cf40ad815a1e8c33f83110015067e0028a37064e2912002c005028e1f944718986800b051c3ee87e5000a067c5678aa3156215bc2f0826f149a069c02e89d8833f00140a387e501e6106420a819f15562a6c2f0856f02b228c40dc806504de176c5228a89034e274c03380dd0e921a540a88039117a0d3440d80a313f5067e002819e848b) (ReplayFast.packedGroup 6 0x1f407681f30262013c2ef8117064e04841678253012604bc34f835d1806026414c41178342005c19380f481db0fd43e687650342045c098804f0bbe03b419381eb01262bba076c769002e2c445838b0d15ea1f7c0768b0f00aa2c1208bc327033d01f601e85e703e6045c0d0807d024f2f943ef8be6822f00f40f984e5034204c42ef8117024e06043ef81c3182106060e18c0e824f045c01e81f309ca068409387df0126060402581ee8303068406b81ee824f070c5b74117807a07cc09885df0342139408b812196b21f7c5ad4117807a13940f985e30262177c02781a1022e012c0c085e911a2206c05180f597121f7c5c3404b87ea1f343b28761026216c417c80f503c6096402541178bc604c42ef804f0342035c0ba81810bd2234440d835901462dda06bc3f50f9a1d943b0804f03420be40f1835d0e861904090407d83420fd43d381170ed204c402780d70c8218cc2d684f3024e087c2cd807c831f063c15541f3807a06840f941f983f2329c3ef8ca883f31f643ea8ca483e706ec14a41ef8386313a0ddc327007906de34487a88243048414441958d421a945c5400b8e3e002a0c7c351073d06060ba857d16b6300c0498b8882eb2d4c5f78093170105c627e81ee82df0624150412d82e21e9a08ac3ef0259007e00f8114819b1b84066408d802e02320a6c375069503ae1ba80ea825f0f14121412b8b8617a2084c463085d02ee3f187e51a5501ce3f1805d180501a61f1832880ab08341eb803f004e16b43e086b30052046c0c0403f87ae009c3e1403d80aa01cc3f187dd0fca00f466e88e319b500f603987e500aa00f42f38069007e2e6a034c0730fca1f8c02a803d0bce01a466c4055807a01cc02a87e50fba1f8c60388e3180901563f287e30256238c47b83a1018e2f9402b805502121b6c05d8b870f82051c5ac412b8bce01a46014073807a01ca084c729021101ce0398bd10faa1f645e788e31799047e27281d880e7441404b853b0c7201cc5e687df02122f3a01fc217007e0752034c6d7041a1f243e78381074201a40ea40f58582046a01ec03d00ba093c00f40c5859a2e1a01ec05d049e00f4029c7e30fca300a01ec03d037a014c5a6403d851a00f204ec3d70e6e1f02029c24f179e1f7c3b4806701ba2f345d987650ec21b4c0148053178e03b45d183d7004e1f02045c4e5179901ce7b98761018901be2df88171032222446984a50b4a17a2031c1f30579017e67f87df1a01010e1618731001500760b784468033119c02f40179eda005a001c003031e086200bc01d064e179c00e82f3079a010c0458073002e00640e9819f07ea1f3c36d87cd02361d843b283cd05e606a41b581e300c61f04319811e808700741e68019034204aa00bc5e7003a04bc037801705e60f3404584d3079a0bcc0d483f50f9a1f3c36d804303a61a1407a811f04ae09cc04e4017802e007400c83cd02570fd43e687cf0eca1b6c0954017825e00741e682f30352179c1c9814d044610441d6849700e6163c0ba82a1002d04be00c822506d609d40cf406f85e60f34037819c825701a40cf402180421a3a00ccf6d0031045e369804280330074193827500320dac14a406f871a0dc40974019803a1e9c263801880c701bc1e682b5037e09aa025c3cd022e1042021c3f50255006600e83270bce007427b80190d0a05c200cc04b0986179c27b82a9003200741e6819d046a06a40318043050609ec124848b079a0fd412a81d28087179c154804b003200741e682350352022c021824903f605c61fa81b6823f047c03c81948087010c143404b855208d400e85e700961be41e6828b05120eac0fc82ac8097179c11a801d079a0aa4045804b04720a4c14283ab04b204aa025c01d079a08d40d485e70552022c27b809d03a6101c0dd804b02e207e4124409d879a08dc04e828507560ab602581d285530aa4193801c855309d400e83f50f9a0f3436e86db00d20a5214ccbad16b22ef40768bee852b0a543ef87d518090a5660387d91805018e0018063031f1a7c23e416f8bae0ac2025c1bb02de063c24c804a852718c41ad425581ea09542b14249849210ac818426b846e09ac1444287846e3c2a0cac1fb049101f647f901f00f901ce1e6839305e6022a00bc68d0f5206543d487ab002e1904039418d831a411211ac2f3003908c62f182350689005e84f80168447163c1c9814d04621a340398641044509d60d0801c84e30a2c31e828484ab0e8c1d9424596de1f645b940c5841a046c00586d50f91007600e805d008d007600e80c502522cb43ef8b2e82531f8c3f28b3c818b0074062805591ee0ea4063875700a903160628b2d0fb22cc2062c7e50fba2cfa00ec01d06d6095400fc2ad0fc61f943ee8d42803b179c062801d003e0ab42eb806b03b1007e06284fd0bce162c127875711ee031c2b183a9075a1994154801f00160da434c401f8e5e1a0c3d0401d818a1f8c3f287dd0252350c1ed85d7003e1f0c358801d03471b741c041298fba1f94127812904e20a52094c24f02520a52062c2930532031412a82ad1eda0b0408f817b034609d462d8245050d09562f3825483471f7c6808cbf185e317416b81a2855b0ab43ef87d91a310ab668a87d51a2d03160628046848b178c11a40c5852600f4127876901ba019c1ff828d02e60e540a986cd048a))) (q (q (ReplayFast.packedGroup 6 0x2e9c03181e716a1018e18c826f176d01860138bc500631f845f3402f80020f6c101402780020f6c2e887c5005e0b2c140827f00c2079c1ed85d10f86057c09f87c50d6218e438a80db07c201ac011820904b6009c0b9803117662d945e78ba301822f2400e811b097e1f22018c7e1177e2ebc1db8062804f008c1ed82030ba201ac3e181cb00061f1435880270e4e00c404287e116e22bc40bd809901fe1f242f2865d0a7e08a2042c7ef17662d945e78bc704c605ec5e44031806219ac3e440618ba201ac17a81d0805f000402181e707b6080c0e580610ba21f143e1863901b60eac0358023041202140b98395000600bc5d98b65179e2e8c57280c101ca2f2478784c1003900be1ed8203004605cc1ca80031bfe17443e286b10f8618e403587e1177e2dc45d78af102ee05340178163023605c42f78566810b01841ed87c50d3e1f0c03587ef05c60a1400180af01421f845b28ae5010a2f1a050cb7115e22fc4042c5c5020d01860308b9104262b7a030c2d505ae2b92021c5d100d6138c0e8400397221f845ce4001800230045f18bfd0086013457687d317fe01845c280030103024c7b68b9880c30fd40268aed05f2016e1178050800707245ab400180860184001800117ca2dfc3e98be7039a09bc0d08b51176e2f840e78ae901a2071c41580fb16d1000602180030d92018400081cf170e2bbc0e680a31062217c04240018d421f4c0e781cd0076071c2e484011eda0004040805b1126041c56c405b8126016a040c1cd038e2b7c0408b6080b72b745af817f16e900063d3816d0cc6073401d80d90d4200043e986f31d861b6c2f685ef097e034c341863315e22e2402d8b5a807700ec05b80b5168901de0498b5a80772b6405c8adc800701840018be50fa611245f34003839a00ec03b81cf00762bbc0308b59057e20ac4318fe91fca0f243d68b5903062bbc1e687a707ea05b47b686cf17360fb407280e9035e2fdc3b4812d0ec22ef40c7825105e6000c208827107660e6c0d24077838e2dba01dc061039e1f4c0e6803b038e11245b8403b9eda0fd403b8081007611245ad4081968e2e7415f826f034220ac5c780fb172d01de2248af080c330145f481cf15e607345ae83f51eda2e7c01d81c716e500ee07282d7016a00ec1be40438c9e01840218bc5179a1a843e984e315ca01dc5b280dd03821b3c5a682bf016a20c440c88ad0fee128c7b68b9105ae042c37a846709b62f0a03bcae5179e1a842e481ad1eda2e4416b80e5020e05fc0578b4d09b62f0c0408161179201dc5bd40818d42172416b817f169a041c05880af01ca2f3c1378bb307d606143d685e501ce05a40408839107a20ec44488670fee21e43fa80a10d9e1f243a48215053602b45e3810f17460f0c1e740ad8ae20c32050c2a50dea00643388ecd08d20c7424f407787b2174c0d5818904de031c2c6875711ee02b410e8f97201a05bc79b82a70455010e3ed87d717ca300c0218b6f03822d640e28aef046620c442f8077170e02160658f6d173501de13781c116b22f940e28aef0466206c44783ff177a0f8c1de80f9042601e4202837306ea2eb402482010e621a0c110824b0f56047402285930141010e1378bbd17ca0ef43d68043170e1a9c03b8aef1eda02dc16c8b9b110603940ee4077970e09bc03b88a1173603bc0db4077977a2fdc07388391036072c051404384de2ef41f18be50b920ef43d684e315de3db41098b9b01ca010c5fb85e501ce05dc41c8bad103622d41e9823316b2174c26d8bd905de02bc0d5810f027e01dc5f7404380ae09bc5de83e3018e02b42c687570db6058c0d780eb1fd22eb44468043080a0dcc3d240618c9e2fa46028bd10fc2301c0308b7301ba07045ae80851716024c36f8b9e810b09bc0e08b5d0776093c1ff8bc107c630145f481c515e60b7c11980b5048220c440d80df1032223c01b810b080a003c091808506e60dd406a8bb103ee0f4c116807904961a0c024406197a2193c60287e1180e09bc5e083e317d201845c5819505b606cc57980b71eda2e7c0a4c0e5029106ce0e58f6d16ba024c5cf4061835a2f443278c050fc2301c1378bc107c62fa42718af305be3db45cf80e504822d742e983d909b62f74030807b0bca039c0bb82ef10722ec405788b50356043c09f8bf30b8a01de27c84250365018660385d309b62f740c48f6d04de2fa406380ad0b1a1d5c03b829d043a40340b78bf3041e109479a8e5b1e5e018479641b783962d62056c58d0eae0d1c063409d99fa1f94691408980ce02b43b5403385fa00ca014c763011200a404e4167851a047a0a8c3b907ca0c7a03ac82b117601d208cc1511a1902ee1fa80bb045d02b606e86d3010e019c1ff818b0e121c3c0fa83b304ba04640f740098eb200240b383870da61b540568595036d069e3968065070e1acc356807f034d061e0c3810e824b04940f9c08f04ba07be091803683530bf40d441eb87a61cb4032834d0d620a7a05dc2f903a5017e05d805e8377322c3f18ca483032dbc3ef8b70824f23dc14a403d9eda00f208bcbbd0fbe2efa076c63b0c7e0d72051cb8701462d6203ecc6d0fc6316a01ec03d034201f40dd80d797361f7c5ce404b8096035a03ec03d00fa16ec2df85c1034204c469787df064e34b203ec03d034201f4193812680fb00f43d387690342) (ReplayFast.packedGroup 6 0x994030c7dd17f5010e01f8043008a017c5e4823b0fba349202fc04500be1f8c5fc405f9792011601e804389ae00fe008803f008a2fdc01e810500862f32022c7e5008a04641328105185a0274049800b1911011601e81050fca011201fc011001e00fc0f087e503c900fe03185e703ae018400b81bb00fa179c00f85df0a76017c01f812880bf179c00f853b0bbe005c0dd8b2d007f030c02f86af034600fa030c5e7003e1fbc3f287df18ba0184031c4d90079018668285bd165e054c118405b82d2016619b830c80ab0934024402f82d200a611e830c80232e340078011005e2d840148327173500a63ec8b9f060e06841378b9500522e5c5c7816d09f20fac0b48356805f00445c887e50fba2e6c11d8b9e803703240ec40098ed20022008c00f01ae2d845ce87d5173e1fbc00a801b172a2e3c1318b96801f00bc007801103862e42008c00f00222e32018c8bf04ed003e01881c3001e00bc5d140318062003c0178ba308922ebc19387df175900c60078ae1005e003c01885e717462ddc5a4827710620c9c42f8bad004603345d3813b176100c62f381bf051a2c74672805d019a3382007c02f0022070c0078bcf00ba1f7c5e6400f838601745e6800f00620112007c1c300ba2f3400780458fb22f42015c7d915e500460088055037e0f2c2f3819c8023015402e802b0796037403386db00220e0c022401180aa017401583cb00ce037436d81bf0022011602c803d02760a52008c0dd0db60f2c0c58309022a0254170808f04ba07f401b8011067a1cec3f6402b87960ffc0d0826f00f2037402486db03e61a0c12681fd043e06340b580450055015e574805715b1016633183ff0316049202bc09315b9015601785e703b60a3402e805197a21f645e64035859e00d2014cb950ade2e5a007c029037a0f5c1ff872d049e0a5c15987c101ba04d434a86c701e2003c3f6824c805308ec014404b8fca010e3ee8c0480830a340ed402f805e1f94039403b8b8616f461d403584a604ba017c7e5005d00c61ff81ea805f1f7402e8bad173630141eb872d00ca025c1ff813503d61a7c5ac8be501de2e1a016c18507d61eb40738839103620741308058805300541eb80dd00361b54044402790720c5c113402582c603c2011c3c50f05008626c8000803b17dc7b0401b84ce015200ac20d02fa1d9c014400b869a0f6c02b80f301560ea400a844f00161f0200ac5ad0d62078c3dc820b0e25003627c857303e1000e00180c51799000e16a82d116f5000600184e10001000e00183270001000e00d800300022e6400a8c0100ba2f2c5cc828f001a1eb400e8bbb16da053447180a8801b2eac006801d89ca2bb200ac00317962f8c000801504de2eec00e83e5059a0a3411d8b5703fe2eaa00ecb8504f2064413481f517562d5c17d8bec8007000c00dc001010e005608f800080072f2c5ff800317c600042728aed001a2eac5e583b717320f945ff837b05a61014447881b02662d5c0b3800080071f5c60040018002000c5f1801500360134576801d17320fc4178805a803b013457681c317fa01441328b57012602ec5c2401b800602f400a81c30006000400a8be316da006c5ab8bff17fa02045c282f90262175c028802500962fb45dd826317e9006e0e48015800602f40018001003600540f481e703a9006e0018be317fa2e1400d81bd01022d5a00dc0010006005400981d4802b000c5e58bfd0fc22ffa001c001002a000400e800317ca2f345c3801b07f609bc5d68bbd07c60dd40108b590146024441582d9059a3fa45778b9b038a22845b780e717ed008600d826f177a0fec5d68b8707ba070429d820316de10dc04f8b9b17ee0b340bb401b970e2f942e88c031eda2e6c16683e500362d6407780910d3e0dec3e283d71759006e6018f6d17362e1c5f283dd0a76066434f8bbd06f20544447885d110602dc0e58aee80073db40018bc517222dec16880930d4a2d341ee828d01b62d941f081cb15ca02dc0a440039eda000c5bf8b930772094c1f2801b07f62e9c1378bb706ea0c140a8888d111e3fa440d802116a2060c44085a31d36138c574402184de2edc0e0853b16d210dc04f80e717c1006e01880039eda000c1fd802116ea2ddc16a83e5076e006c5a2826f16f20dd4202888f1036065c1ac813f02ea0acc39580f70b2214dc05f8f668037070426d801a8043000c7b685d10d4a0b6c010826f09c60c0401d80d91d7a074403380dd07fe01e408890a100923ac43dd8ebb0c7a18ec75f864d1d563ad402085ef02123ae2010c0030ba2062472580970a761c7c21b8157013e16e4283813702be072c19f400380061f845c440039eda008400187e100ed00867b685d103120f740cc8097051a14ec31c84370d8e1a5434b87c90b72086c27e855d005a072c18082db09a2136c09e802102061f845ed401d805e00041ed85d1004e2f3400e83fb040a14843958bad0f8a043438a8bef0d6219f401181e716b1008e1ac8319105e2ef445b807f07161ea42b6858d067213e45fb401d97362f3402181cb15de0b4c60183e50ba2008c04b828d177a2dbc1bc80e5003a20f47f48867111a00d420281b5076e2fdc0bd8bac803b0a345b780e507b61f143588639031203a40d78bf702c6046c0bd87c9003a05c41234027800201841fd85210e56009c38a8bdf178a)) (q (ReplayFast.packedGroup 6 0x134001cf6d0012001c0018005001e004a004c00900060112003c0090096000e00b800b1eda00640d0801b060e00540018005001e31546238c57000e08fc60440038006002e00d800b0031000e7b6801b047e000c0028011068a20e440d801b00320c1c0d0800d190609dc612400d80220d147f488cf0bc60074067800c803b304c640856f0255006619380050059000e00d8327000a000c592801f0032001400187df164e00740058b04803f08fc00d401d800600143ef8b2715f2024c0678b2080370c9c002802480333db40084015800a000c570400d859e039406183231841001e2f0800c800b005400280070006179c02080138006179c00981d6802b00142f380090061001600384491eda005406e86cf000e0a5c0df81a107ea00240018079000a0c1c09d80d900360074024868301da1ca41ae869f0c7a00a418a815b0eda178400f801916ea00345ca401985ae006200fcb51168a2d4c05b8393043e07b43d5848b169d006601a8b8116fe05142b780b500de3a940858ea700323a8200dcadf00ae2bba002c01501ba1b3c0038297037e00242f3801b003a03345e08b9f16ba00145c5401d96b22e1c5cd80051779006e001802b15dd00560038449003608fc7b68009048a001c00d8139059600542f3801f019a1e9c3678b8b173e0d1407283ed0039007e011801500122dbc6028b9b170e1eb400f402384de001a00fc34510720fb40c2802f044d005600d80150fb2000c11f8af2802b000c0048aee800f002400385e7003e0054146800303b500562f3800700060762003cf6d004e005409d804f037e00240018007011a03d401e8121172e2f845fb802317d5001e0138015009e06fc004853d0242064c2f0800702561f7c468836f17e100161f483050782060c13b80b304a60b3c415883106fe218c42f85a90f5e1ec402f82a304da037c07080e303be081c01b800502c6029a013c015047e006e0019100802b0a54004c327001100362b7801a80130174023800380120054021800d0005005600680270529000e0138003002900a60288be0804f00241fa81a100060034019814e801b0c9c004c00909ca012a004c009001a033c01e40098006002401387e517ed009e0018bc8801b0114004c03911c600a4001cf6d0005001e601800d17dd000e001800700120f440d440098012139414a400984de001e00484e5000e009c016cbad0fbe2eba013c0070006139402a8295038604840c081170182052c0278bf0800f00240038ba1000e000c013830700220fa4004803b175205a42b78058804f001c00484e5004b2eb43ec8bb0800f000c2728055000e00945c78027060e2d1c5b0814b1729009e5cd87d9173d009600183f5006614f400381790006139402a844905fa0e9401283b507d20c1401387d916ba060c5b98b8b02d2039c168825302c9009e18283b50bc22d645c38c0516de00b40b48027022500965de87d91781001e0e1800389ca012c02a805b00061f945a68b910016033c01f400380b6139402a808b16b2012c137802500e244140078069000e2e6c5de8003170e07fc5f24025804a014c5b74025801e019c1ff874917de009403a835880b71394022402787da1eb40c181b1004e0a4202ac1c909ca0154009804a80ab13940e4804480a7005c5d68bbd16b2052c5f74051972e2d545fb8beb00462e0a01dc009001e2d8a018c0450c9d002618a8008805f0c145de402383360844011402982ba2fea00dc0310255005e18a8f6d001100565fc87df17ed00260048327001e0044004801700520fd411782fd0bce00a400d824504de0fd40e9801502aa015200ac53d005e15bc00a402f87da00bc3ec8bbd00b62fba017cbf3005e2bca00dc01b059100a6193802907960a540c087ef03920fb40d4853d0326060402887df177e00ec0b4814080a3300c5de826317dd00a61938028805f16f411840298bce074c11f829480370fd417e822e802b097c3ec8bee8013005c008800f0bce014400d83e50fc61f7400a823b16e600245e080e702d220e440d80290e6600bc5c5818716ba3f8409f806c805f1ccc2f380091782039c7f4888d02d20f940a883730d121eac3d1856d0e92020c2cf8140805314f412f802917e5005629e8b71180e00543f78bbf032600bc5f8401b80a2005c008800f0bce2d941f68061179e01945e8800900c6014c41c801b030e075200dc85d0e661eb45b283ed030a179c5bd8253078e207418181d5078e0f5400d810f02aa2f1405783430d4e03f2032c27d04f209940d38bc516f62d34195805280c72f1c29e85e701362d94004802f176501863ea8bd10fde00545e3826317650146022800f0bce01440ea405396ca039c5d940518bbe06e4025c053179a1f7c5e740458096014201fcbc501262dea00bc017064e00fa00bc00f007e005c022808d0bce07245fb80bb02b10116008800f007e005c5b5804517ee2e0c061809315d607245aa4045807e005c0228bf700f60f2c3ec87df1a760e3c1fa82fd0821011609d8be0802f00fc01e8045002e13b401e83f50276049a00bc03f0022005c26b803c80bf0b3c7b04017807a04ec0d0801707da178c0cf81f90f4e04040728253059e0292022c03f034200fc00783270286010e09d803c807f004401f804500be2f24021806316aa01841eb872d04f21f040a38b8280c7) (ReplayFast.packedGroup 1 0x30016001c002800109ae0022002c6e10009002e26a80008007000c010400980062ff2003c00315d900060018000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31978 : (runProg 6 (evenMask 217) (s31978,get4 s31978 0) p31978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z4362,Z927,Z927⟩,⟨Z1606,(R (R Z5049 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6454,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z4600,Z1137,Z1137⟩,⟨(R u104 Z1857 104),Z5436,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u84 Z2667 84),Z6839,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨Z1251,Z4774,Z1251,Z1251⟩,⟨(R u109 Z2116 109),Z5722,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u104 Z2882 104),Z7098,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z618,(R (R Z4103 u12 12) u76 76),Z618,Z618⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4959 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2266 u12 12),Z6078,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3066,Z7507,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),Z4407,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6542,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3642,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1169,Z4664,Z1169,Z1169⟩,⟨(R Z1946 u40 40),Z5500,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2748,Z6904,Z2748,Z2748⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3996,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1327,Z4829,Z1327,Z1327⟩,⟨Z2173,Z5797,Z2173,Z2173⟩,⟨Z2975,Z7119,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z710 80),Z4134,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1484 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6154,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u128 128),Z7645,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1034 84),Z4496,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1762,Z5184,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6658,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3724,Z281,Z281⟩,⟨Z1193,Z4702,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5545,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2780,Z7017,Z2780,Z2780⟩⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,⟨Z1357,Z4901,Z1357,Z1357⟩,⟨Z2197,Z5866,Z2197,Z2197⟩,⟨Z2995,Z7152,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z807 80),Z4194,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6247,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7738,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,Z4538,Z1098,Z1098⟩,⟨Z1828,Z5279,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6769,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z303,Z3799,Z303,Z303⟩,⟨(R Z1222 u20 20),(R (R Z4738 u12 12) u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5604,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2840,Z7059,Z2840,Z2840⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4076 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1402,(R (R Z4923 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R u127 Z3037 127),Z7323,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4316,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z5023 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z957 u20 20),Z4379,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1640 80),Z5060,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z6474,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z154,Z3595,Z154,Z154⟩,⟨Z1144,Z4607,Z1144,Z1144⟩,⟨(R u104 Z1861 104),Z5458,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u84 Z2672 84),Z6846,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3881,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u93 Z1281 93),Z4802,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z5739,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z7103,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4108 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1444 84),(R (R Z4963 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2270,Z6094,Z2270,Z2270⟩,⟨(R u64 Z3071 64),Z7532,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),Z4435,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1734,Z5132,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6558,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1173,Z4676,Z1173,Z1173⟩,⟨(R Z1950 u40 40),Z5506,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2756,Z6927,Z2756,Z2756⟩⟩,⟨⟨(R u104 Z398 104),Z4009,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1336,Z4839,Z1336,Z1336⟩,⟨Z2177,Z5809,Z2177,Z2177⟩,⟨Z2983,Z7125,Z2983,Z2983⟩⟩,⟨⟨Z715,Z4146,Z715,Z715⟩,⟨(R u93 Z1489 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2307 45),Z6178,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3103 u128 128),Z7657,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1038 84),Z4503,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1788 u39 39),Z5213,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),Z6678,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z288,Z3735,Z288,Z288⟩,⟨Z1200,Z4711,Z1200,Z1200⟩,⟨(R u103 Z2015 103),Z5555,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,Z7037,Z2784,Z2784⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4051 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1362,(R (R Z4908 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2210,Z5939,Z2210,Z2210⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z817 80),Z4212,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1510 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6266,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7751,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z4543,Z1111,Z1111⟩,⟨Z1838,Z5304,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6797,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3813,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u84 Z1228 84),(R (R Z4742 u12 12) u76 76),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 Z2070 104),Z5633,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2847,Z7064,Z2847,Z2847⟩⟩,⟨⟨Z531,(R (R Z4082 u12 12) u76 76),Z531,Z531⟩,⟨Z1408,(R (R Z4928 u12 12) u76 76),Z1408,Z1408⟩,⟨(R Z2240 u111 111),Z6022,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3044 127),Z7340,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6394,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z4384,Z962,Z962⟩,⟨(R Z1654 u128 128),Z5070,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z6494,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3619,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1148,Z4616,Z1148,Z1148⟩,⟨Z1868,Z5467,Z1868,Z1868⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z3976 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1293 93),Z4810,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z5744,Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z7108,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,(R (R Z4114 u12 12) u76 76),Z671,Z671⟩,⟨(R u84 Z1454 84),(R (R Z4968 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2280,Z6118,Z2280,Z2280⟩,⟨Z3082,Z7588,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1026 84),Z4455,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1751,Z5150,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z260,Z3674,Z260,Z260⟩,⟨Z1179,Z4687,Z1179,Z1179⟩,⟨(R u104 Z1963 104),Z5523,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2769,Z6959,Z2769,Z2769⟩⟩,⟨⟨Z429,Z4016,Z429,Z429⟩,⟨Z1346,Z4857,Z1346,Z1346⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨Z2987,Z7131,Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),Z4172,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6198,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7690,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z4519,Z1042,Z1042⟩,⟨(R u103 Z1798 103),Z5229,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),Z6690,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1205,Z4716,Z1205,Z1205⟩,⟨(R (R u103 Z2029 103) u111 111),Z5574,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2810 u39 39),Z7044,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z492,(R (R Z4056 u12 12) u76 76),Z492,Z492⟩,⟨Z1374,(R (R Z4912 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨Z3028,Z7203,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4238,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6350,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7778,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1118,Z4548,Z1118,Z1118⟩,⟨Z1848,Z5310,Z1848,Z1848⟩,⟨Z2640,Z6819,Z2640,Z2640⟩⟩,⟨⟨(R u103 Z335 103),Z3825,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1235,(R (R Z4748 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u104 Z2074 104),Z5648,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u64 Z2855 64),Z7083,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z556,(R (R Z4087 u12 12) u76 76),Z556,Z556⟩,⟨Z1412,(R (R Z4934 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨Z3056,Z7363,Z3056,Z3056⟩⟩,⟨⟨(R Z905 u20 20),Z4347,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z972 84),Z4401,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5096,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6514,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3635,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1160,Z4656,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5478,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),Z6867,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3991,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1316,Z4820,Z1316,Z1316⟩,⟨Z2164,Z5750,Z2164,Z2164⟩,⟨Z2959,Z7113,Z2959,Z2959⟩⟩,⟨⟨(R Z695 u16 16),Z4123,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2293 u76 76),Z6134,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3092,Z7625,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1030 84),Z4472,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1756,Z5173,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨Z1183,Z4696,Z1183,Z1183⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨Z2775,Z6975,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z4035,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z4873,Z1353,Z1353⟩,⟨Z2187,Z5858,Z2187,Z2187⟩,⟨Z2991,Z7139,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z756 80),Z4179,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6218,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3201,Z7734,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨(R u93 Z1077 93),Z4532,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5253,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6724,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z297,Z3773,Z297,Z297⟩,⟨Z1215,(R (R Z4733 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5581,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u127 Z2822 127),Z7055,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4070 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1386,(R (R Z4917 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2224,Z5986,Z2224,Z2224⟩,⟨(R u127 Z3032 127),Z7235,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4247,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6358,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3278 64),Z7835,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,Z4580,Z1124,Z1124⟩,⟨Z1852,Z5425,Z1852,Z1852⟩,⟨(R Z2653 u20 20),Z6826,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u103 Z346 103),Z3856,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1241,Z4755,Z1241,Z1241⟩,⟨(R u45 Z2084 45),Z5700,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u104 Z2869 104),Z7089,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4098 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1420,(R (R Z4954 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2250,Z6058,Z2250,Z2250⟩,⟨Z3062,Z7368,Z3062,Z3062⟩⟩,⟨⟨(R u84 Z921 84),Z4354,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5044 u12 12) u76 76),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2497 49),Z6434,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z4364,Z934,Z934⟩,⟨(R u64 Z1624 64),(R (R Z5051 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z6458,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z139,Z3591,Z139,Z139⟩,⟨Z1140,Z4603,Z1140,Z1140⟩,⟨Z1858,Z5437,Z1858,Z1858⟩,⟨(R u84 Z2669 84),Z6841,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z359,Z3873,Z359,Z359⟩,⟨Z1254,Z4799,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5734,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2885 104),Z7100,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4104 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R (R Z4960 u12 12) u76 76),Z1440,Z1440⟩,⟨(R Z2267 u12 12),Z6082,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3067,Z7509,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),Z4414,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,Z5120,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,Z4667,Z1170,Z1170⟩,⟨(R Z1947 u40 40),Z5501,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2749,Z6905,Z2749,Z2749⟩⟩,⟨⟨(R u104 Z395 104),Z4006,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1329,Z4831,Z1329,Z1329⟩,⟨Z2174,Z5803,Z2174,Z2174⟩,⟨Z2976,Z7121,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z711 80),Z4135,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1485 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z6158,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3100 u128 128),Z7646,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1035 84),Z4498,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1763,Z5185,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6662,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z3726,Z282,Z282⟩,⟨Z1195,Z4703,Z1195,Z1195⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5547,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2781,Z7022,Z2781,Z2781⟩⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,⟨Z1358,(R (R Z4904 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2198,Z5869,Z2198,Z2198⟩,⟨Z2996,Z7155,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z811 80),Z4206,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1507 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6250,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7748,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,Z4539,Z1105,Z1105⟩,⟨Z1832,Z5299,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6770,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z306,Z3800,Z306,Z306⟩,⟨(R Z1224 u20 20),(R (R Z4739 u12 12) u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5605,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2841,Z7061,Z2841,Z2841⟩⟩,⟨⟨Z512,(R (R Z4078 u12 12) u76 76),Z512,Z512⟩,⟨Z1403,(R (R Z4924 u12 12) u76 76),Z1403,Z1403⟩,⟨(R Z2236 u111 111),Z6010,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3038 127),Z7332,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z958 u20 20),Z4381,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1644 80),Z5067,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3613,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1145,Z4610,Z1145,Z1145⟩,⟨(R u104 Z1862 104),Z5460,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u84 Z2673 84),Z6849,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3922,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u93 Z1286 93),Z4803,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z5740,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z7104,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4110 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1448 84),(R (R Z4964 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2271,Z6102,Z2271,Z2271⟩,⟨Z3072,Z7559,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),Z4444,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1735,Z5133,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6562,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,Z4679,Z1174,Z1174⟩,⟨(R u104 Z1951 104),Z5512,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2757,Z6947,Z2757,Z2757⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z4010,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1341,Z4849,Z1341,Z1341⟩,⟨Z2178,Z5811,Z2178,Z2178⟩,⟨Z2984,Z7126,Z2984,Z2984⟩⟩,⟨⟨Z722,Z4152,Z722,Z722⟩,⟨(R u93 Z1490 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6182,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u128 128),Z7679,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1039 84),Z4506,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1789,Z5216,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6681,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z3741,Z289,Z289⟩,⟨Z1201,Z4712,Z1201,Z1201⟩,⟨(R u103 Z2016 103),Z5567,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,Z7040,Z2785,Z2785⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4052 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1368,(R (R Z4909 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2211,Z5954,Z2211,Z2211⟩,⟨Z3009,Z7161,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z818 80),Z4219,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1527 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6270,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7761,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z4544,Z1114,Z1114⟩,⟨(R u104 Z1845 104),Z5305,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2616 113),Z6799,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3818,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1230,(R (R Z4745 u12 12) u76 76),Z1230,Z1230⟩,⟨(R u104 Z2071 104),Z5643,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u64 Z2849 64),Z7065,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4083 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1409,(R (R Z4931 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2241 u111 111),Z6030,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3049,Z7344,Z3049,Z3049⟩⟩,⟨⟨Z900,Z4333,Z900,Z900⟩,⟨(R u29 Z1565 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2474 80),Z6402,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),Z4385,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5089,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6498,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3620,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1154,Z4651,Z1154,Z1154⟩,⟨(R Z1894 u39 39),Z5469,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2687 49),Z6864,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z385,Z3979,Z385,Z385⟩,⟨Z1304,Z4815,Z1304,Z1304⟩,⟨Z2158,Z5745,Z2158,Z2158⟩,⟨(R Z2942 u125 125),Z7109,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z688,(R (R Z4115 u12 12) u76 76),Z688,Z688⟩,⟨(R u84 Z1457 84),(R (R Z4970 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2285,Z6122,Z2285,Z2285⟩,⟨Z3086,Z7590,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1027 84),Z4459,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1753,Z5153,Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6586,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3675,Z261,Z261⟩,⟨Z1180,Z4688,Z1180,Z1180⟩,⟨(R u104 Z1964 104),Z5526,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2771,Z6971,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z4859,Z1347,Z1347⟩,⟨Z2184,Z5854,Z2184,Z2184⟩,⟨Z2988,Z7133,Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),Z4174,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4991 u12 12) u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),Z6206,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7698,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4527,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5230,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6694,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z294,Z3761,Z294,Z294⟩,⟨Z1209,Z4722,Z1209,Z1209⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5577,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u127 Z2815 127),Z7046,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z502,(R (R Z4062 u12 12) u76 76),Z502,Z502⟩,⟨Z1380,(R (R Z4914 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2218,Z5974,Z2218,Z2218⟩,⟨Z3029,Z7218,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4239,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6353,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3275 64),Z7779,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1119,Z4556,Z1119,Z1119⟩,⟨(R u104 Z1849 104),Z5418,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2650 u20 20),Z6820,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u103 Z336 103),Z3829,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u84 Z1238 84),(R (R Z4749 u12 12) u76 76),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2075 104),Z5693,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u64 Z2858 64),Z7085,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z557,(R (R Z4094 u12 12) u76 76),Z557,Z557⟩,⟨Z1413,(R (R Z4935 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2245,Z6050,Z2245,Z2245⟩,⟨(R u64 Z3057 64),Z7364,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4350,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2491 49),Z6422,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z4403,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5097,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6518,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3637,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1161,Z4659,Z1161,Z1161⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6876,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3992,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1321,Z4822,Z1321,Z1321⟩,⟨Z2165,Z5754,Z2165,Z2165⟩,⟨Z2962,Z7115,Z2962,Z2962⟩⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,⟨(R u29 Z1474 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2294 u76 76),Z6142,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3093,Z7638,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1031 84),Z4476,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1759,Z5175,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6634,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨Z1186,Z4698,Z1186,Z1186⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨Z2776,Z6976,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z4890,Z1354,Z1354⟩,⟨Z2188,Z5860,Z2188,Z2188⟩,⟨Z2992,Z7140,Z2992,Z2992⟩⟩,⟨⟨(R Z776 u111 111),Z4182,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1503 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨Z3202,Z7735,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5264,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6738,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z298,Z3793,Z298,Z298⟩,⟨Z1216,(R (R Z4734 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5582,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7056,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4071 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1394,(R (R Z4918 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨Z3033,Z7250,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4313,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6362,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3279 64),Z7844,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z4584,Z1131,Z1131⟩,⟨Z1853,Z5426,Z1853,Z1853⟩,⟨(R Z2654 u20 20),Z6829,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z347,Z3857,Z347,Z347⟩,⟨Z1242,Z4758,Z1242,Z1242⟩,⟨(R u45 Z2090 45),Z5718,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u104 Z2872 104),Z7095,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4099 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1426,(R (R Z4955 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2253,Z6062,Z2253,Z2253⟩,⟨(R u64 Z3063 64),Z7390,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4355,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),Z6442,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z4374,Z936,Z936⟩,⟨(R Z1627 u16 16),(R (R Z5052 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6466,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3593,Z141,Z141⟩,⟨Z1142,Z4604,Z1142,Z1142⟩,⟨Z1859,Z5441,Z1859,Z1859⟩,⟨(R u84 Z2670 84),Z6842,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z365,Z3874,Z365,Z365⟩,⟨(R u29 Z1255 29),Z4800,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5735,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2888 u128 128),Z7101,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4106 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1441 84),(R (R Z4961 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2268 u12 12),Z6086,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 Z3069 64),Z7522,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1020 84),Z4422,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,Z5121,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6550,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1171,Z4668,Z1171,Z1171⟩,⟨(R Z1948 u40 40),Z5503,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2750,Z6907,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z396 80),Z4007,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1330,Z4834,Z1330,Z1330⟩,⟨Z2175,Z5805,Z2175,Z2175⟩,⟨Z2978,Z7122,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z712 80),Z4139,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1486 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6162,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3101 u128 128),Z7653,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1036 84),Z4499,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z5188,Z1765,Z1765⟩,⟨Z2575,Z6666,Z2575,Z2575⟩⟩,⟨⟨Z285,Z3729,Z285,Z285⟩,⟨Z1196,Z4704,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5553,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2782,Z7028,Z2782,Z2782⟩⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,⟨Z1359,(R (R Z4906 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2199,Z5875,Z2199,Z2199⟩,⟨Z2997,Z7156,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z812 80),Z4210,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1508 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6254,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7749,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,Z4540,Z1107,Z1107⟩,⟨Z1833,Z5300,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6772,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3810,Z308,Z308⟩,⟨(R Z1226 u20 20),(R (R Z4740 u12 12) u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5606,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2844,Z7062,Z2844,Z2844⟩⟩,⟨⟨Z524,(R (R Z4079 u12 12) u76 76),Z524,Z524⟩,⟨Z1406,(R (R Z4926 u12 12) u76 76),Z1406,Z1406⟩,⟨(R Z2237 u111 111),Z6014,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3042 127),Z7333,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4327,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4382,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1646 80),Z5068,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2513 113),Z6482,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3614,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1146,Z4611,Z1146,Z1146⟩,⟨(R u104 Z1863 104),Z5464,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u84 Z2674 84),Z6850,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z3974 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1287 93),Z4806,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨(R u113 Z2933 113),Z7105,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4111 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),(R (R Z4966 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2274,Z6106,Z2274,Z2274⟩,⟨Z3080,Z7569,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z35,Z35⟩,⟨(R u84 Z1024 84),Z4447,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1736,Z5142,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6574,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3661,Z244,Z244⟩,⟨Z1175,Z4680,Z1175,Z1175⟩,⟨(R u104 Z1961 104),Z5515,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2762,Z6948,Z2762,Z2762⟩⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,⟨Z1343,Z4855,Z1343,Z1343⟩,⟨Z2181,Z5812,Z2181,Z2181⟩,⟨Z2985,Z7128,Z2985,Z2985⟩⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,⟨(R u93 Z1491 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6186,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7680,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1040 84),Z4507,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1791 u39 39),Z5217,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),Z6682,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z3756,Z290,Z290⟩,⟨Z1203,Z4714,Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z5572,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,Z7041,Z2786,Z2786⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4054 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1369,(R (R Z4910 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨Z3023,Z7165,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z819 80),Z4231,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1528 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7776,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1116,Z4546,Z1116,Z1116⟩,⟨Z1846,Z5307,Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6808,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3821,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u84 Z1232 84),(R (R Z4746 u12 12) u76 76),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 Z2072 104),Z5644,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u64 Z2851 64),Z7066,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4084 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1410,(R (R Z4932 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨Z3052,Z7353,Z3052,Z3052⟩⟩,⟨⟨Z901,Z4334,Z901,Z901⟩,⟨(R u29 Z1567 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6406,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z4387,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6506,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3632,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1155,Z4652,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5475,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3983,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1307,Z4816,Z1307,Z1307⟩,⟨Z2159,Z5747,Z2159,Z2159⟩,⟨Z2946,Z7111,Z2946,Z2946⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4116 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z4972 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2290 u76 76),Z6126,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3087,Z7598,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1028 84),Z4462,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1754,Z5159,Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6590,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3708,Z262,Z262⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨(R u104 Z1965 104),Z5527,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2773,Z6972,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z4861,Z1348,Z1348⟩,⟨Z2185,Z5855,Z2185,Z2185⟩,⟨Z2989,Z7135,Z2989,Z2989⟩⟩,⟨⟨Z750,Z4175,Z750,Z750⟩,⟨Z1500,(R (R Z4992 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3169 64),Z7715,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4528,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5240,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6719,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨Z1210,Z4723,Z1210,Z1210⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5578,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u127 Z2818 127),Z7047,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z504,(R (R Z4064 u12 12) u76 76),Z504,Z504⟩,⟨Z1381,(R (R Z4915 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u127 Z3030 127),Z7227,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4243,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6354,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3276 64),Z7789,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1120,Z4564,Z1120,Z1120⟩,⟨(R u104 Z1850 104),Z5419,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2651 u20 20),Z6822,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z341 103),Z3830,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1239 84),Z4753,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2076 104),Z5694,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2863 u40 40),Z7086,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4095 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1414,(R (R Z4952 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2247,Z6054,Z2247,Z2247⟩,⟨Z3060,Z7365,Z3060,Z3060⟩⟩,⟨⟨(R Z907 u20 20),Z4351,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5042 u12 12) u76 76),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3401,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),Z4404,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5109,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6526,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z183 84),Z3639,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1165,Z4660,Z1165,Z1165⟩,⟨Z1943,Z5496,Z1943,Z1943⟩,⟨(R Z2731 u125 125),Z6894,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u104 Z392 104),Z3994,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1322,Z4827,Z1322,Z1322⟩,⟨Z2166,Z5757,Z2166,Z2166⟩,⟨Z2965,Z7116,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z708 80),Z4131,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),(R (R Z4976 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6146,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3094,Z7640,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1032 84),Z4479,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1760,Z5180,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6638,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z269,Z3718,Z269,Z269⟩,⟨Z1190,Z4699,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5538,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2777,Z6977,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z4898,Z1355,Z1355⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨Z2993,Z7141,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z805 80),Z4183,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1504 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6238,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3203,Z7736,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,Z4535,Z1091,Z1091⟩,⟨Z1826,Z5265,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6741,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z299,Z3794,Z299,Z299⟩,⟨Z1217,(R (R Z4736 u12 12) u76 76),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5584,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7057,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4074 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1395,(R (R Z4919 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2229,Z5994,Z2229,Z2229⟩,⟨Z3034,Z7285,Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3280 64),Z7846,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,Z4595,Z1133,Z1133⟩,⟨(R u104 Z1855 104),Z5427,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u84 Z2663 84),Z6830,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨(R u84 Z1244 84),Z4764,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2110 109),Z5719,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u104 Z2876 104),Z7096,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4100 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4956 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2254,Z6066,Z2254,Z2254⟩,⟨(R u64 Z3064 64),Z7492,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4356,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5047 u12 12) u76 76),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),Z6450,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,Z4378,Z954,Z954⟩,⟨(R u80 Z1638 80),(R (R Z5054 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z148,Z3594,Z148,Z148⟩,⟨Z1143,Z4606,Z1143,Z1143⟩,⟨Z1860,Z5449,Z1860,Z1860⟩,⟨Z2671,Z6843,Z2671,Z2671⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3875,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u29 Z1266 29),Z4801,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨Z2893,Z7102,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4107 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1443,(R (R Z4962 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2269,Z6090,Z2269,Z2269⟩,⟨(R u64 Z3070 64),Z7524,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1021 84),Z4432,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1729,Z5122,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6554,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,Z4675,Z1172,Z1172⟩,⟨Z1949,Z5504,Z1949,Z1949⟩,⟨Z2754,Z6911,Z2754,Z2754⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z4008,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1335,Z4835,Z1335,Z1335⟩,⟨Z2176,Z5807,Z2176,Z2176⟩,⟨Z2979,Z7123,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z713 80),Z4143,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1487 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6170,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3102,Z7654,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1037 84),Z4500,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1787 u39 39),Z5209,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),Z6674,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨Z1198,Z4710,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5554,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2783,Z7029,Z2783,Z2783⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4050 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1360,(R (R Z4907 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2209,Z5915,Z2209,Z2209⟩,⟨Z2998,Z7158,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z813 80),Z4211,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6258,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3209 u125 125),Z7750,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z4542,Z1108,Z1108⟩,⟨Z1834,Z5303,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6796,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,Z3811,Z321,Z321⟩,⟨(R Z1227 u20 20),(R (R Z4741 u12 12) u76 76),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 Z2067 104),Z5620,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u64 Z2845 64),Z7063,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z525,(R (R Z4080 u12 12) u76 76),Z525,Z525⟩,⟨Z1407,(R (R Z4927 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2238 u111 111),Z6018,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3043 127),Z7334,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4328,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4383,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1649 80),Z5069,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2514 113),Z6486,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3615,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1147,Z4615,Z1147,Z1147⟩,⟨Z1864,Z5466,Z1864,Z1864⟩,⟨Z2675,Z6851,Z2675,Z2675⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z3975 u12 12) u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u93 Z1292 93),Z4809,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5743,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7107,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4112 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1452,(R (R Z4967 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2276,Z6114,Z2276,Z2276⟩,⟨Z3081,Z7575,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z4452,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1737,Z5145,Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1177,Z4683,Z1177,Z1177⟩,⟨(R u104 Z1962 104),Z5516,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2768,Z6956,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z4856,Z1345,Z1345⟩,⟨Z2182,Z5814,Z2182,Z2182⟩,⟨Z2986,Z7130,Z2986,Z2986⟩⟩,⟨⟨(R Z745 u16 16),Z4156,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7688,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1041 84),Z4518,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z1796 103),Z5219,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),Z6683,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨Z1204,Z4715,Z1204,Z1204⟩,⟨(R u103 Z2022 103),Z5573,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z7043,Z2787,Z2787⟩⟩,⟨⟨Z491,(R (R Z4055 u12 12) u76 76),Z491,Z491⟩,⟨Z1370,(R (R Z4911 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2215,Z5962,Z2215,Z2215⟩,⟨(R u127 Z3026 127),Z7168,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u80 Z823 80),Z4236,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1529 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z6278,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7777,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,Z4547,Z1117,Z1117⟩,⟨Z1847,Z5308,Z1847,Z1847⟩,⟨Z2628,Z6811,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z333 103),Z3823,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u84 Z1234 84),(R (R Z4747 u12 12) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 Z2073 104),Z5645,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2853,Z7082,Z2853,Z2853⟩⟩,⟨⟨Z551,(R (R Z4086 u12 12) u76 76),Z551,Z551⟩,⟨Z1411,(R (R Z4933 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨Z3054,Z7355,Z3054,Z3054⟩⟩,⟨⟨(R Z904 u20 20),Z4336,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6410,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z4399,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5093,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6510,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3633,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1158,Z4655,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5476,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6866,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3990,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1310,Z4817,Z1310,Z1310⟩,⟨Z2161,Z5748,Z2161,Z2161⟩,⟨Z2958,Z7112,Z2958,Z2958⟩⟩,⟨⟨(R Z694 u16 16),Z4122,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2291 u76 76),Z6130,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3088,Z7601,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1029 84),Z4471,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1755,Z5160,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3710,Z263,Z263⟩,⟨Z1182,Z4695,Z1182,Z1182⟩,⟨(R u104 Z1966 104),Z5528,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2774,Z6973,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z4862,Z1349,Z1349⟩,⟨Z2186,Z5857,Z2186,Z2186⟩,⟨Z2990,Z7138,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4178,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6214,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7725,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨(R u93 Z1076 93),Z4531,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,Z5241,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z6721,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3765,Z296,Z296⟩,⟨Z1211,Z4724,Z1211,Z1211⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5579,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7054,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4066 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,(R (R Z4916 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2223,Z5982,Z2223,Z2223⟩,⟨(R u127 Z3031 127),Z7233,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u80 Z827 80),Z4246,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1533 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6355,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3277 64),Z7825,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1121,Z4572,Z1121,Z1121⟩,⟨(R u104 Z1851 104),Z5424,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2652 u20 20),Z6823,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u103 Z344 103),Z3854,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1240 84),Z4754,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2082 104),Z5698,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2867,Z7088,Z2867,Z2867⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4096 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1417,(R (R Z4953 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2248,Z6055,Z2248,Z2248⟩,⟨Z3061,Z7366,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z920 84),Z4352,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6430,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3405,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z4406,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5111,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3641,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1167,Z4663,Z1167,Z1167⟩,⟨(R Z1945 u40 40),Z5499,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,Z6895,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z393 80),Z3995,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1323,Z4828,Z1323,Z1323⟩,⟨Z2170,Z5770,Z2170,Z2170⟩,⟨Z2973,Z7118,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z709 80),Z4132,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1483 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z6150,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3098,Z7643,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1033 84),Z4495,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1761,Z5183,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6654,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3719,Z270,Z270⟩,⟨Z1191,Z4700,Z1191,Z1191⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5539,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2778,Z6979,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,⟨Z1356,Z4899,Z1356,Z1356⟩,⟨Z2191,Z5864,Z2191,Z2191⟩,⟨Z2994,Z7143,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z806 80),Z4184,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1505 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6246,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7737,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨Z1827,Z5271,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6757,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3797,Z300,Z300⟩,⟨Z1221,(R (R Z4737 u12 12) u76 76),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5601,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7058,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z510,(R (R Z4075 u12 12) u76 76),Z510,Z510⟩,⟨Z1396,(R (R Z4922 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨Z3035,Z7311,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4315,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,(R (R Z5022 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u109 Z2365 109),Z6374,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1134,Z4599,Z1134,Z1134⟩,⟨(R u104 Z1856 104),Z5434,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2665,Z6832,Z2665,Z2665⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R u84 Z1245 84),Z4765,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2115 109),Z5721,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u104 Z2878 104),Z7097,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z564,(R (R Z4102 u12 12) u76 76),Z564,Z564⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4957 u12 12) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2259,Z6074,Z2259,Z2259⟩,⟨(R u64 Z3065 64),Z7501,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z926,Z4359,Z926,Z926⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5048 u12 12) u76 76),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),Z6451,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31978 ok31978)
