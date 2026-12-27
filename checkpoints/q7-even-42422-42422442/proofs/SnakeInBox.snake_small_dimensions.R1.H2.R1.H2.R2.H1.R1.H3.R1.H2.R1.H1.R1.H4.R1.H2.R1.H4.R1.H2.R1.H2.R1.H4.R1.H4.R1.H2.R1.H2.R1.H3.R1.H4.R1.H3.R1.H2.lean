import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s32868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 1098997066737025112) (lf 57349)) (node (lf 11142328850567594852390) (lf 918834384642531382) (lf 1071946878650286116) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 7822284264148849655836) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 9150539929242110165056) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121271134789642) (lf 3260743) (lf 1098968476816801800) (lf 9887797121271134789642)) (node (lf 93696104730989123407855638) (lf 117653516173379) (lf 1044942872669454404) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 9371954882630858309662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 909421) (lf 85222083428360) (lf 909421) (lf 909421))) (node (node (lf 237595) (lf 3187075) (lf 891803990382395404) (lf 237595)) (node (lf 1564827) (lf 1116979579208007710) (lf 1564827) (lf 1564827)) (node (lf 9150593986187843141784) (lf 8264961094718503436332) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204444672215) (lf 747682760227078164) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88858040197222780681601030) (lf 107212987547678) (lf 7305793440084505690132) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 954868684320047168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095064) (lf 9371810779537410097204) (lf 123709958095064) (lf 123709958095064)) (node (lf 1139548160517701820) (lf 1071947981182058534) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1108015261108060268) (lf 1335435)) (node (lf 1417385) (lf 918839888039215168) (lf 8707691956389057855526) (lf 1417385)) (node (lf 61028331806791) (lf 9150593952646429409308) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150634525732254580904) (lf 1144024264971239496) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3375445) (lf 1071957873766367240) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1135024762163740739) (lf 8781695123058330501190) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 7084369471799921393704) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 118757658394632) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 100066498117686) (lf 891795194289242126) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 783720903363379244) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 9150548925446248644652) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 1130537656821645332) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174565) (lf 900827139132686376) (lf 7969732112650693017622) (lf 31338833174565)) (node (lf 98530627489893313900199942) (lf 1117004867975446604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 7379562420672666271798) (lf 1990887) (lf 1990887)) (node (lf 1040505) (lf 1130533261190987832) (lf 1040505) (lf 1040505)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 91262015356936) (lf 11074183301)) (node (lf 31339638464533) (lf 1116999922857476160) (lf 8707908129171172032550) (lf 31339638464533)) (node (lf 5436448841) (lf 7084360459103108497438) (lf 5436448841) (lf 5436448841)) (node (lf 8389500973) (lf 9150593979034708475980) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822230220957885309060) (lf 3391835) (lf 118753162035208) (lf 7822230220957885309060)) (node (lf 11511308769138242404392) (lf 1144050653250650179) (lf 9076870070726705397868) (lf 11511308769138242404392)) (node (lf 48934106603593) (lf 7896107275837910876200) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104933028053) (lf 138001057775628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1843357) (lf 123158389784672) (lf 891820483057057806) (lf 1843357)) (node (lf 8523358271) (lf 900815593186852910) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 7822284274044454305838) (lf 6241755165) (lf 6241755165)) (node (lf 8121032761) (lf 1062934734277804054) (lf 8121032761) (lf 8121032761))) (node (node (lf 128105521160359) (lf 1008900880973979692) (lf 8707836062781040951318) (lf 128105521160359)) (node (lf 48933703852103) (lf 1135024764043100246) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 9298113876334496874550) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 1130534361507938372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 1071938082556772360) (lf 13355901063)) (node (lf 103915996881045) (lf 112155421147171) (lf 1062950674377605176) (lf 103915996881045)) (node (lf 64327135043605) (lf 9150449838557864919070) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449960527) (lf 9150593983432754987092) (lf 7449960527) (lf 7449960527))) (node (node (lf 7896026205551489900690) (lf 3342697) (lf 90162369511436) (lf 7896026205551489900690)) (node (lf 9150449853405433594008) (lf 1008892088639291420) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709622509721) (lf 1144006672785195048) (lf 123709622509721) (lf 123709622509721)) (node (lf 69827109511223) (lf 90170355646478) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274378863047984037892) (lf 918841536836894748) (lf 1071984262045827086) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1008905282778824756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 9371909855430677545006) (lf 6376054863) (lf 6376054863)) (node (lf 9187586568371679461560) (lf 1071946881670430756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 59926403915789) (lf 918833285130903604) (lf 8781478931584518651940) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 8264898035527627112476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986815079) (lf 9371846814931498893376) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 1107994370387132486) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 1130533264412213352) (lf 155655)) (node (lf 11745452199) (lf 954870335600754742) (lf 8707836070477622345764) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 9298023790048298139676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 9150548936441364922432) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536651) (lf 3391821) (lf 972868784883023880) (lf 43433863536651)) (node (lf 135802102669491) (lf 963886874261880867) (lf 8707836088069808390212) (lf 135802102669491)) (node (lf 48934106488855) (lf 8264916056523206393896) (lf 48934106488855) (lf 48934106488855)) (node (lf 909393) (lf 90170355646472) (lf 909393) (lf 909393))) (node (node (lf 1302683) (lf 3506557) (lf 107757508788236) (lf 1302683)) (node (lf 2056371) (lf 810740302104395816) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 864785691690139692) (lf 761931) (lf 761931)) (node (lf 136905775308983) (lf 882790749048438804) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100617059377319) (lf 1008893184392585246) (lf 7969885233938512265236) (lf 100617059377319)) (node (lf 125907840344261) (lf 1135012669415194688) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 8265060178308352278580) (lf 827427) (lf 827427)) (node (lf 115457101795695841518534718) (lf 1107976778201088038) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 1130537662861443182) (lf 7158066364012550996100)) (node (lf 1466419) (lf 107215269249088) (lf 7969876236634862157862) (lf 1466419)) (node (lf 61028197523471) (lf 6641584558137745408030) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 9298122893429356281928) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 3539285) (lf 107757508788232) (lf 10182981059645083369476)) (node (lf 1515577) (lf 1117015863829921888) (lf 1062968266563715152) (lf 1515577)) (node (lf 135804116164759) (lf 7822239234749645635624) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 129752774836232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302685) (lf 107215269855296) (lf 747687700647411726) (lf 1302685)) (node (lf 12953559221) (lf 900814493675225132) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 9371954890327439704108) (lf 2056395) (lf 2056395)) (node (lf 8121147497) (lf 747682760361295894) (lf 8121147497) (lf 8121147497))) (node (node (lf 57728185999399) (lf 954855490918711336) (lf 7305739397988488773654) (lf 57728185999399)) (node (lf 127008023060679) (lf 117657945423950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 8265006136212335362102) (lf 1925315) (lf 1925315)) (node (lf 8523620417) (lf 1130537659237564472) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1105927) (lf 3522869) (lf 5368823816) (lf 1105927)) (node (lf 93089501971846011145191444) (lf 1144019866924638272) (lf 7305793459875714990136) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 9150395795362336374814) (lf 1728595) (lf 1728595)) (node (lf 130307900154029) (lf 9372062994310682837068) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 3318163) (lf 134148203872264) (lf 47832447049751)) (node (lf 101717107974297) (lf 1144052856904466556) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 9371846801737359360040) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641074869) (lf 127553751547916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1008911880251736216) (lf 138548666662979) (lf 108857020432398) (lf 1008911880251736216)) (node (lf 8523341855) (lf 963865987970154542) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 9298023799943902789678) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554777) (lf 1130537656955863062) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637881001) (lf 1144008871808360492) (lf 7305658340891777351716) (lf 15637881001)) (node (lf 48933166964745) (lf 1144037460855996512) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 9150593966940080570422) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 108859906195526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989884648439812) (lf 3473729) (lf 891795194289242120) (lf 1188989884648439812)) (node (lf 9002857885867424759956) (lf 963882476215304259) (lf 9002983986652628320312) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 9150485867354883948574) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 61030076637231) (lf 9298167937122211463254) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10268893333) (lf 3178869) (lf 127550328258572) (lf 10268893333)) (node (lf 499755) (lf 756691609017712670) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 9150548923247225389096) (lf 123709622493385) (lf 123709622493385)) (node (lf 65428660084791) (lf 16844980238) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125905692598437) (lf 963856087935901724) (lf 6789077440436839301140) (lf 125905692598437)) (node (lf 1581241) (lf 864791194214334518) (lf 1581241) (lf 1581241)) (node (lf 15101321431) (lf 9372062977818008420398) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 882796796832153638) (lf 1040507) (lf 1040507))) (node (node (lf 11068532865973856010252) (lf 954870335466537012) (lf 7969876235535350530084) (lf 11068532865973856010252)) (node (lf 128107668906181) (lf 7895981168451274506268) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 8265060184905422045248) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 138004279394384) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1130537662458789992) (lf 1204357)) (node (lf 16040583343) (lf 1008906383028650038) (lf 8781695104366632828964) (lf 16040583343)) (node (lf 130305886871749) (lf 7896125283639350624284) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751456828358694338600) (lf 9298167925027583557696) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593105864873598982) (lf 3539277) (lf 1098969576328445960) (lf 9961593105864873598982)) (node (lf 135802102669479) (lf 1008922877850550356) (lf 9076861041537218084932) (lf 135802102669479)) (node (lf 65426780905495) (lf 9150368779262130241576) (lf 65426780905495) (lf 65426780905495)) (node (lf 860241) (lf 101165472088072) (lf 860241) (lf 860241))) (node (node (lf 10478020865789331144716) (lf 89620667891740) (lf 1071965570347876364) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 918826693161484328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 9150449846254446313516) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 1130522263658627092) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100617059360903) (lf 774711505823563816) (lf 8560262109091584475156) (lf 100617059360903)) (node (lf 125907840311429) (lf 1008916277895102536) (lf 125907840311429) (lf 125907840311429)) (node (lf 942147) (lf 8265096207105371308084) (lf 942147) (lf 942147)) (node (lf 1148555360443678910) (lf 891813891691561016) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483101701) (lf 3408169) (lf 939622408) (lf 2483101701)) (node (lf 12282388627) (lf 963875884313002048) (lf 8560181054193896308774) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 9150341752166807830558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 9298276015816687157320) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 3473751) (lf 1098986069003108360) (lf 99516071190661)) (node (lf 35737953558569) (lf 1135030259721961539) (lf 1071984262045827152) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 7527136365566029725736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434528969722038816768052) (lf 134150821412872) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12953313433) (lf 112160387203139) (lf 1044925280483049486) (lf 12953313433)) (node (lf 12684992669) (lf 963864888458526764) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 7084369475098456277038) (lf 6510321749) (lf 6510321749)) (node (lf 66528440295481) (lf 882790749182656534) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727112224777) (lf 1008913530189774888) (lf 8781478923887937257494) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 139648178307150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 9298059833138968330294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024097) (lf 138001863278660) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 134148203331592) (lf 4764803079)) (node (lf 101716973740181) (lf 109964249645128) (lf 8781532985775163473976) (lf 101716973740181)) (node (lf 16309215443) (lf 9150404802561591132190) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 1117010363385823310) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834835) (lf 3514795) (lf 1071975465952673800) (lf 100615582834835)) (node (lf 136901614297241) (lf 783712107270357020) (lf 136901614297241) (lf 136901614297241)) (node (lf 12691900407449987498056) (lf 8265060171711282511912) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9298276040563618513108) (lf 138004682096652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 417827) (lf 756694358065217564) (lf 1071965570347876366) (lf 417827)) (node (lf 17114341567) (lf 1144009973065302062) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 9371846805035894243374) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 828752501791981604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745468587) (lf 1008901980485607470) (lf 8707610890496253411364) (lf 11745468587)) (node (lf 44535120437257) (lf 7084261378811794538524) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 9372062982216054931510) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 1044943975603830854) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989886728839172) (lf 3195205) (lf 828752495148040200) (lf 1188989886728839172)) (node (lf 1499191) (lf 1135019264605519939) (lf 9076870042139403075640) (lf 1499191)) (node (lf 119311307415701) (lf 9298077834343338311710) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452463) (lf 9298276029010826690656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563877015) (lf 3342709) (lf 891794094777597964) (lf 14563877015)) (node (lf 94905178124558540946620442) (lf 819742003801014302) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762026649) (lf 9371954888128416448552) (lf 136903762026649) (lf 136903762026649)) (node (lf 113039213253971786519461942) (lf 129752774836238) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 99517413499013) (lf 1135014318951071772) (lf 738671708118220820) (lf 99517413499013)) (node (lf 680003) (lf 963870386016665654) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 7379562419573154644020) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 91269867634726) (lf 2056427) (lf 2056427))) (node (node (lf 15906218149) (lf 1008905279020490804) (lf 891802891542118436) (lf 15906218149)) (node (lf 1044953874296258756) (lf 7084360458003596869660) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6912794663) (lf 954868679756595264) (lf 6912794663) (lf 6912794663)) (node (lf 3244303) (lf 138005084799056) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1130534364192292972) (lf 1204359)) (node (lf 12953444525) (lf 1135007169977540662) (lf 7305739406784581795878) (lf 12953444525)) (node (lf 129756131049668) (lf 963856087936253980) (lf 129756131049668) (lf 129756131049668)) (node (lf 136904835670185) (lf 9372081002112122585152) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 101160438923272) (lf 82814444134824463330082835)) (node (lf 105015642742935) (lf 1008923975214694486) (lf 1062958370958999622) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 810740297138339880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 108862053597192) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 92369916723240) (lf 1108015258624950284) (lf 1302559)) (node (lf 4362575901) (lf 1008898685709058088) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 8265060173910305767468) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968232630) (lf 1130533258775068692) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8486285992611741450374) (lf 878300894658461736) (lf 9076861015148939018260) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 112160387219532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 9150593965840568942644) (lf 1990885) (lf 1990885)) (node (lf 8523849849) (lf 1130522266074546232) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 5368807432) (lf 4630618117)) (node (lf 1482805) (lf 1008911876090257472) (lf 1062940778772955174) (lf 1482805)) (node (lf 53331750412361) (lf 9150359766565317345310) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501035) (lf 1144026463994495052) (lf 8389501035) (lf 8389501035))) (node (node (lf 7822122132367603810436) (lf 3277145) (lf 1062958370958917640) (lf 7822122132367603810436)) (node (lf 66524816023605) (lf 1144037463741677664) (lf 9003056061838852423768) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 9371810772940340330536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320629) (lf 137998641561612) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1286297) (lf 116558433779779) (lf 1044926379994693646) (lf 1286297)) (node (lf 1564735) (lf 1144008873553674284) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 9371765740242601426990) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077785) (lf 972862741730230294) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11342766245) (lf 900827139401121836) (lf 972859988790345750) (lf 11342766245)) (node (lf 44535120453701) (lf 1135023664531472468) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 9371864823832450269238) (lf 7047258181) (lf 7047258181)) (node (lf 991297) (lf 1130531062973005892) (lf 991297) (lf 991297)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 891794094777597960) (lf 2617434119)) (node (lf 103916265447573) (lf 1008916280780783688) (lf 8781541992974418231352) (lf 103916265447573)) (node (lf 48933972369477) (lf 864777995108745246) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135037413930401964) (lf 1135030259721961550) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118207768879239) (lf 3342691) (lf 1099005860212703240) (lf 118207768879239)) (node (lf 136901614280873) (lf 918820096091717660) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043093) (lf 963862685006020648) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023543) (lf 85222083428366) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 864780749122306076) (lf 130849266335758) (lf 1466531)) (node (lf 17114325151) (lf 918833290231250996) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 1008901980485697582) (lf 6510338135) (lf 6510338135)) (node (lf 136904835801273) (lf 137999715794980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15772016811) (lf 878301994975412276) (lf 828752496758816804) (lf 15772016811)) (node (lf 57730333810761) (lf 9371657643955939688476) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 7896107289032050409536) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 1071965573368102982) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217805837) (lf 3342661) (lf 972867685371379720) (lf 42334217805837)) (node (lf 65424767508503) (lf 116559171977294) (lf 8707755023276515573828) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 8265096195010743402526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654017663150) (lf 10401972232) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 119309428007061) (lf 3277175) (lf 90165322481676) (lf 119309428007061)) (node (lf 1548443) (lf 86871619780638) (lf 1548443) (lf 1548443)) (node (lf 136903761928345) (lf 7084360466799689891884) (lf 136903761928345) (lf 136903761928345)) (node (lf 140204444672243) (lf 135250333057038) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8412526037914533249156) (lf 864777994370547742) (lf 7305739396888977145876) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1144014371111813174) (lf 1728707) (lf 1728707)) (node (lf 6510288977) (lf 7896071253637961613364) (lf 6510288977) (lf 6510288977)) (node (lf 139104664527069) (lf 1044926383417786406) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 25841409253391) (lf 1144013269854871604) (lf 9076689887159191650340) (lf 25841409253391)) (node (lf 15772262603) (lf 8264961085922410414108) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1135012667535769664) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1062968269717995608) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3326231) (lf 1130537661385048152) (lf 90117)) (node (lf 11142328842320922066958) (lf 100066497511478) (lf 1098968476817162276) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 7896071240443822080028) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 9298113881832055013440) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121271134789636) (lf 3293511) (lf 828753594659684360) (lf 9887797121271134789636)) (node (lf 93696104703966975552176150) (lf 123151745400899) (lf 1062957271447371844) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 6641602578033813061672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7449976913) (lf 137998641561608) (lf 7449976913) (lf 7449976913))) (node (node (lf 253979) (lf 3219847) (lf 91264834125836) (lf 253979)) (node (lf 2056383) (lf 1134993977717522462) (lf 2056383) (lf 2056383)) (node (lf 9150593986187708924056) (lf 9150404810258172526636) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 140204444672183) (lf 1130494775867523092) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88859811084653856798556166) (lf 963857187447529502) (lf 882786896194338836) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 963875883574804544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 8265042163909842763828) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 1130534359494672422) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3260709) (lf 1108015258960576620) (lf 1597579)) (node (lf 1581229) (lf 918839882200670272) (lf 9002839861568947552294) (lf 1581229)) (node (lf 44535523106831) (lf 9298167905236374257692) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020816129196200) (lf 8265096218100487585864) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1220629) (lf 3391829) (lf 1098979471933243400) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1135024766928781398) (lf 9003056051943247773766) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 7379517376979811090472) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 138003205521416) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 86441664369572064459407374) (lf 100065759223862) (lf 82468740972558) (lf 86441664369572064459407374)) (node (lf 4094009373) (lf 810742501127651372) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 9298122878036193493036) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 1107970730417373204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 22542605918217) (lf 918826688060915747) (lf 9076536757075279380502) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 1135019266484961356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 7527136373262611120182) (lf 1892547) (lf 1892547)) (node (lf 8523817057) (lf 1071957876786708536) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 101158827966472) (lf 13221666949)) (node (lf 64325255864357) (lf 1135012670153392192) (lf 8781695105466144456742) (lf 64325255864357)) (node (lf 6510223437) (lf 810734799580200990) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 9298167931624653324364) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 3440987) (lf 127550328799240) (lf 1237015)) (node (lf 11511308769138242388008) (lf 1144050657881211000) (lf 9076897092324469669996) (lf 11511308769138242388008)) (node (lf 66526426882133) (lf 8265042157312772997160) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028021) (lf 107762541953036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1581209) (lf 136350381834360) (lf 107757508788238) (lf 1581209)) (node (lf 4228309039) (lf 918829991696367662) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 7896071250339426730030) (lf 8389369885) (lf 8389369885)) (node (lf 8120901689) (lf 1130533258909286422) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416524453) (lf 1008913530458210348) (lf 8781623039076013375510) (lf 12416524453)) (node (lf 57729796874311) (lf 1144031963297857622) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9150548930943806783542) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 1098986071620747332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 1107966880112607240) (lf 13356032135)) (node (lf 134702322458773) (lf 112155421147203) (lf 1098979471933440056) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 9298023791147809767454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 9298167936022699835476) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026202252887867526) (lf 3244399) (lf 91262015356940) (lf 7896026202252887867526)) (node (lf 9150418326558640242840) (lf 1116978479696379932) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 136903762043081) (lf 8265096200508301541416) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440148023) (lf 101165472088078) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414891845003001860) (lf 89620667285532) (lf 1108013059601661966) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 1116991673835913268) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 9150593962542034059310) (lf 6376054815) (lf 6376054815)) (node (lf 1121531562716496056) (lf 1107975678689460260) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11068532865973856059428) (lf 98966985883700) (lf 9002839860469435924516) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 9297915703657241051164) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 918839882334961728) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 1130538759688732742) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3473693) (lf 1071984265065775208) (lf 548871)) (node (lf 16040452267) (lf 963870386754863158) (lf 9002983975657512042532) (lf 16040452267)) (node (lf 100344237589254090412032012) (lf 9371810766343270563868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121032777) (lf 9298122889031309770816) (lf 8121032777) (lf 8121032777))) (node (node (lf 43433863667727) (lf 3440973) (lf 1044926379994693640) (lf 43433863667727)) (node (lf 105015777091751) (lf 963886874261880899) (lf 8781623064364780814404) (lf 105015777091751)) (node (lf 65426915254295) (lf 9297933724652820332584) (lf 65426915254295) (lf 65426915254295)) (node (lf 893033) (lf 137999715434504) (lf 893033) (lf 893033))) (node (node (lf 1269907) (lf 3359103) (lf 1062957271447273484) (lf 1269907)) (node (lf 1400987) (lf 819747501359153192) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 7822284272944942678060) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 1130512368053829652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96218610196615) (lf 1008913529518686238) (lf 8560181044298291658772) (lf 96218610196615)) (node (lf 112713432342661) (lf 1144019868669952064) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 963869282075787316) (lf 942183) (lf 942183)) (node (lf 140204310388959) (lf 1130538757541249062) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1108016360619688046) (lf 1089541)) (node (lf 3691421747) (lf 954868685058244672) (lf 8707745999584586399782) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 6715371534432717832222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 9150593976835685220424) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 3359063) (lf 972885277557686280) (lf 99516071190675)) (node (lf 35737953558581) (lf 1117015860944044099) (lf 1071975465952673872) (lf 35737953558581)) (node (lf 135804653068487) (lf 8264961092519480180776) (lf 135804653068487) (lf 135804653068487)) (node (lf 112434676557187077582389332) (lf 138004547862536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12953313437) (lf 109961363914787) (lf 828752495148040206) (lf 12953313437)) (node (lf 16980123837) (lf 918828892184739884) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 9372080991117006307372) (lf 1663131) (lf 1663131)) (node (lf 8121147481) (lf 1130494776001740822) (lf 8121147481) (lf 8121147481))) (node (node (lf 57727112241161) (lf 954870334661230632) (lf 828744800177422358) (lf 57727112241161)) (node (lf 118210990497927) (lf 123155503644750) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 9150449851752004452406) (lf 1925283) (lf 1925283)) (node (lf 1024121) (lf 1107986673805738040) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 118753161494536) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 1144021520621748288) (lf 882806687403638840) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 7084369466302363254814) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 9372081008709192351820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256632915856606773254) (lf 3375457) (lf 135247849717768) (lf 10256632915856606773254)) (node (lf 136901614297269) (lf 711654513232298012) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769429) (lf 918826688195428392) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664461525) (lf 138004279394316) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 139648916717694) (lf 972886377069330446) (lf 303139)) (node (lf 12953575607) (lf 1008901984243941422) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 9371810776238875213870) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554745) (lf 1107970730551590934) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1044936279962468516) (lf 878301994572759086) (lf 747687703466000420) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 1135043455740772472) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 9298167919530025418806) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 138001997496390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3506497) (lf 1044917583901540360) (lf 9740205152082650513412)) (node (lf 9002839869819446395028) (lf 1008918473160097859) (lf 8707908139066776682552) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 9298059819944828796958) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438094895) (lf 9371954913417183887446) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094462613) (lf 3195253) (lf 130849265795084) (lf 101715094462613)) (node (lf 516147) (lf 774706007527227422) (lf 516147) (lf 516147)) (node (lf 136904298930389) (lf 9298122875837170237480) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826975031351) (lf 118757658394638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517145063557) (lf 963877533110681628) (lf 675621313334919188) (lf 99517145063557)) (node (lf 565315) (lf 918834389742878774) (lf 565315) (lf 565315)) (node (lf 17114603743) (lf 7379517383576880857140) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 1130511269750145062) (lf 2072827) (lf 2072827))) (node (node (lf 11611234469) (lf 963869282075697204) (lf 8707745998485074772004) (lf 11611234469)) (node (lf 1044953874296258756) (lf 8264916049926136627228) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927719) (lf 9150503900445091135552) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 129752774836304) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1108013062084804712) (lf 1335429)) (node (lf 131403384971431) (lf 1008906378532118582) (lf 9003074047650059616292) (lf 131403384971431)) (node (lf 130306960629957) (lf 8265060165114212745244) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915977) (lf 9371954901322555981888) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3359055) (lf 1107976775717404680) (lf 1204243)) (node (lf 135802102669463) (lf 1117009263874179139) (lf 9003083072441500418116) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 9371729708147047514152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 138001057775624) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606868) (lf 85772108062748) (lf 118753162035212) (lf 10478164998020038606868)) (node (lf 1548349) (lf 92369177919528) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 9298023798844391161900) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 1044920335634071572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875364007) (lf 783718705078321192) (lf 8707836061681529323540) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 1117002668952191048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 9298113875234985246772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443547838) (lf 1130512370469748792) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 90162369495048) (lf 4630585349)) (node (lf 16308953267) (lf 963875879145463872) (lf 8781541983078813581350) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 9371702681051725103134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 9372081006510169096264) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 3539287) (lf 108857020432392) (lf 117108257235077)) (node (lf 66524816023607) (lf 1135030264486920288) (lf 1099005860212703312) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 864783492666884136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187076642734132) (lf 135250333057032) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15100797081) (lf 10939990094) (lf 1071946878649925646) (lf 15100797081)) (node (lf 16980091053) (lf 1008900884732313644) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 7527091332868290822190) (lf 6510321741) (lf 6510321741)) (node (lf 66528440164409) (lf 1130511268676403222) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 57728185999369) (lf 1116985077504344104) (lf 9002839852772854530070) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 963886878691082324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 9371846809433940754486) (lf 1876069) (lf 1876069)) (node (lf 1024065) (lf 972885282054144068) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1543626759) (lf 3277113) (lf 135247849177096) (lf 1543626759)) (node (lf 99517816152213) (lf 954873085252239432) (lf 9002893914660080746552) (lf 99517816152213)) (node (lf 14430134419) (lf 9297978755151535980574) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598604) (lf 1135024762163740750) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118207768879251) (lf 3162467) (lf 1098997064119549960) (lf 118207768879251)) (node (lf 106115288703129) (lf 810733705034629148) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691900407449987481672) (lf 9150503887250951602216) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9298276040563618513076) (lf 134150821412876) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 878294296783290396) (lf 1107994367903711246) (lf 1351843)) (node (lf 12819292335) (lf 819754098428919860) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 918829986730311726) (lf 14832738461) (lf 14832738461)) (node (lf 136905641238745) (lf 891802896575283236) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611234443) (lf 1116988373153112110) (lf 8781397866791225835556) (lf 11611234443)) (node (lf 57730333745221) (lf 7895918118056491204636) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 9372080996614564446262) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 1130531063107223622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 3227973) (lf 882795691481792520) (lf 1006739467)) (node (lf 31339772796967) (lf 1135019269370642508) (lf 891820483728162884) (lf 31339772796967)) (node (lf 134704738771093) (lf 1008893184392675358) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654017663206) (lf 9372063005305799114848) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 119309428007063) (lf 3162487) (lf 747687700647411724) (lf 119309428007063)) (node (lf 1564861) (lf 864778000074801182) (lf 1564861) (lf 1564861)) (node (lf 136904298930377) (lf 9372080988917983051816) (lf 136904298930377) (lf 136904298930377)) (node (lf 113038991888536552793096246) (lf 130852286480398) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229502117) (lf 756694358199435294) (lf 8560027921910960783380) (lf 125906229502117)) (node (lf 1614019) (lf 1008906382290452534) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 7527136372163099492404) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 137999850012710) (lf 2072701) (lf 2072701))) (node (node (lf 15906349229) (lf 1008913530995081268) (lf 7969885242734605287460) (lf 15906349229)) (node (lf 127557845983430) (lf 8264952078723155656732) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040927463) (lf 963875879145553984) (lf 16040927463) (lf 16040927463)) (node (lf 3424531) (lf 138005219033168) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1099008061853302892) (lf 1335431)) (node (lf 1433773) (lf 1135014320695902262) (lf 828753596270444582) (lf 1433773)) (node (lf 129757137707210) (lf 1008892084881047580) (lf 129757137707210) (lf 129757137707210)) (node (lf 1117020816129425608) (lf 918844280381472840) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 3211601) (lf 972878680487821320) (lf 10134659219)) (node (lf 135801968320663) (lf 1008923970718318659) (lf 8560262136579375169606) (lf 135801968320663)) (node (lf 119311441748167) (lf 8264952085320225423400) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 138001997414408) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696838159) (lf 95667712712750) (lf 828743699054886926) (lf 34636696838159)) (node (lf 8389140541) (lf 1116985076766146600) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1008900880974069804) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 1071941933398343700) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322021408760414342) (lf 819747502097350696) (lf 9076870022348193775636) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 954875281389813836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 9298167918430513791028) (lf 1876163) (lf 1876163)) (node (lf 1040509) (lf 1044936279022436408) (lf 1040509) (lf 1040509)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 127550328242184) (lf 2483200005)) (node (lf 64325255864371) (lf 1008913531800387648) (lf 1071947978161913894) (lf 64325255864371)) (node (lf 5436465225) (lf 9371720695450234617886) (lf 5436465225) (lf 5436465225)) (node (lf 68726792478797) (lf 8265096220299510841420) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7822230220957885309074) (lf 3293529) (lf 1071965570347876360) (lf 7822230220957885309074)) (node (lf 66524279119913) (lf 1135043453861691459) (lf 9003074076237361938520) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 7527172394363048755240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 90170355646476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12953297049) (lf 117658684162134) (lf 1071947978161569806) (lf 12953297049)) (node (lf 4362592311) (lf 810743600639279150) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 7379562416274619760686) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 1130522263792844822) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128104447402149) (lf 918841537910636588) (lf 1044917583902015510) (lf 128104447402149)) (node (lf 48933166964805) (lf 1144030863786229844) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 963870381587415094) (lf 7047258149) (lf 7047258149)) (node (lf 8120967233) (lf 1062957274601717828) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 81369229328392) (lf 4764917767)) (node (lf 101716973625493) (lf 1117002671837872200) (lf 9076689898154307928120) (lf 101716973625493)) (node (lf 64327403610181) (lf 7822284265248361283614) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 1144037459110920270) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782161559) (lf 3178857) (lf 1099008059235991560) (lf 118209782161559)) (node (lf 136901614280857) (lf 85772108152860) (lf 136901614280857) (lf 136901614280857)) (node (lf 119311441764505) (lf 1008898681950814248) (lf 119311441764505) (lf 119311441764505)) (node (lf 69827109511283) (lf 85222217662478) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351717) (lf 864776894858919964) (lf 135247849717774) (lf 1351717)) (node (lf 9371810785588483047582) (lf 98966247686196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338127) (lf 1144009971320078382) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933528) (lf 972867689868099620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8633859947400709554314) (lf 864790095440904244) (lf 7969822192339821985828) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 7084306414808068325404) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 8265042170506912530496) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 1130534361642156102) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9887652997285959254020) (lf 3162439) (lf 1044925280483049480) (lf 9887652997285959254020)) (node (lf 65424633258007) (lf 116553870327875) (lf 9002902928456405270596) (lf 65424633258007)) (node (lf 8117540287063797563540) (lf 8265105202209998159902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654017630382) (lf 16844423176) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14564139161) (lf 3309943) (lf 1044925280483049484) (lf 14564139161)) (node (lf 2056381) (lf 954849992622374942) (lf 2056381) (lf 2056381)) (node (lf 9150593986187843240136) (lf 7896017206044386557996) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136905775538391) (lf 698140415546802196) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8412526040113556504708) (lf 878307491057238046) (lf 828743700665794580) (lf 8412526040113556504708)) (node (lf 1613893) (lf 900825488791502912) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8265006135112823734324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703836) (lf 1130531060959739942) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34637770711055) (lf 864791194952532022) (lf 972867685371740196) (lf 34637770711055)) (node (lf 13758980235) (lf 7379562406379015110684) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1144019866924728384) (lf 16577847527) (lf 16577847527)) (node (lf 3162391) (lf 1130533263338471512) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 1130538760896692312) (lf 155653)) (node (lf 11142328850567594852366) (lf 100060793167926) (lf 1107975676206120996) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 8265006121918684200988) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 9371900858127027437632) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 3342663) (lf 891803990382395400) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 136347495546947) (lf 1071964470836330564) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 7084324435803647606824) (lf 1761367) (lf 1761367)) (node (lf 909417) (lf 85222217662472) (lf 909417) (lf 909417))) (node (node (lf 221203) (lf 3391869) (lf 1044926379994693644) (lf 221203)) (node (lf 1466539) (lf 1144001176972279838) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 7379562415175108132908) (lf 778333) (lf 778333)) (node (lf 136905775440087) (lf 828747553519894548) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88859811120682653817520134) (lf 963857187447791646) (lf 8560172037099036901396) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1008911879848591424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 9298059832039456702516) (lf 942181) (lf 942181)) (node (lf 2089087) (lf 1098969578946330662) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1130538762238869612) (lf 1335443)) (node (lf 1581225) (lf 105564055650368) (lf 9076626837863919976486) (lf 1581225)) (node (lf 61028331806735) (lf 9371954881531346681884) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117020815994978472) (lf 9298113886230101524552) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46731190509587) (lf 3424597) (lf 1107986671322202120) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 1144031961552699427) (lf 9076861042636729712710) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 7527091329569755938856) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 127553751547912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12819095703) (lf 105564056256576) (lf 1044917583901540366) (lf 12819095703)) (node (lf 8389107757) (lf 819749700382408748) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 9150593961442522431532) (lf 2056403) (lf 2056403)) (node (lf 66528440393817) (lf 1130538756333289492) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112241189) (lf 918841537642201128) (lf 7305658333195195957270) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 1144026465739718732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 864791189248278582) (lf 1892515) (lf 1892515)) (node (lf 1040481) (lf 1130534360702631992) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 107756703039496) (lf 13221798021)) (node (lf 64325255864341) (lf 1135012667535679552) (lf 9076861025044543668262) (lf 64325255864341)) (node (lf 6510223433) (lf 7896017198347805163550) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639757) (lf 9371954907919625748556) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650327059) (lf 3473755) (lf 129749620490248) (lf 30238650327059)) (node (lf 106115288719541) (lf 1144052854756982908) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 9150485872852442087464) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641205973) (lf 138001863180300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1843353) (lf 136349643374659) (lf 1044942872669356046) (lf 1843353)) (node (lf 4228309023) (lf 95667712802862) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 8265006131814288850990) (lf 15101305045) (lf 15101305045)) (node (lf 66527500640313) (lf 1130534358420930582) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15637749925) (lf 1116987273641484332) (lf 9076861016248450646038) (lf 15637749925)) (node (lf 44535120453641) (lf 1117015863091724384) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9298122883533751631926) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1107993270875504708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 108862792450183) (lf 3408193) (lf 747680004065902600) (lf 108862792450183)) (node (lf 6936804533563976614036) (lf 112163272900684) (lf 8707836081472738623544) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 9371810767442782191646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523735087) (lf 9371954912317672259668) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026205551489900678) (lf 3285391) (lf 108856348885004) (lf 7896026205551489900678)) (node (lf 9150449853405433495704) (lf 1134992878205894684) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 119311441666201) (lf 9298113868637915480104) (lf 119311441666201) (lf 119311441666201)) (node (lf 69826975260759) (lf 107762541953038) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044026257412) (lf 107212853329948) (lf 1108015258624950286) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 1135006072345428020) (lf 12953559225) (lf 12953559225)) (node (lf 6375989279) (lf 9298167915131978907694) (lf 6375989279) (lf 6375989279)) (node (lf 1121530463204868280) (lf 828753601303609382) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11068532857727317475340) (lf 98961281540148) (lf 7305793448880598712356) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 9371702679952213475356) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7822338327135587500096) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 138003205521488) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 1130534363923857512) (lf 77978150488493595035746308)) (node (lf 12819226791) (lf 963870381587324982) (lf 9076770951952484466724) (lf 12819226791)) (node (lf 100344827939109294114947084) (lf 918820091125661724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032745) (lf 9371909865326282195008) (lf 8121032745) (lf 8121032745))) (node (node (lf 9961593097067773902854) (lf 3457357) (lf 1062940778772611080) (lf 9961593097067773902854)) (node (lf 135802505339063) (lf 963886881576763476) (lf 9002983993249698086980) (lf 135802505339063)) (node (lf 65426781003799) (lf 7084333443002902364200) (lf 65426781003799) (lf 65426781003799)) (node (lf 7315726417) (lf 91269867290632) (lf 7315726417) (lf 7315726417))) (node (node (lf 1269899) (lf 3383707) (lf 108857020432396) (lf 1269899)) (node (lf 2056363) (lf 864783497632940072) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 7896071249239915102252) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 137998642053140) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100616656707719) (lf 1116979577060089886) (lf 972858889278717972) (lf 100616656707719)) (node (lf 125908377247941) (lf 109961363963976) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 1008905279020580916) (lf 843843) (lf 843843)) (node (lf 140204310388927) (lf 882806692436803640) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 872488965) (lf 3309863) (lf 1130538762373087342) (lf 872488965)) (node (lf 12282405043) (lf 954868679756505152) (lf 8781532975879558823974) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 7084306415907579953182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 9298167929425630068808) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 3408215) (lf 1044942872669356040) (lf 117108257235091)) (node (lf 31339772813353) (lf 1117015865977405536) (lf 1098997064119550032) (lf 31339772813353)) (node (lf 122609976533143) (lf 9150404808059149271080) (lf 122609976533143) (lf 122609976533143)) (node (lf 112434676557187077582389300) (lf 130852286480392) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15100797085) (lf 109962102767688) (lf 891802890870751246) (lf 15100797085)) (node (lf 12685058221) (lf 94568201175084) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 7084360467899201519662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147449) (lf 828747553654112278) (lf 8121147449) (lf 8121147449))) (node (node (lf 31338833158153) (lf 963877533915988008) (lf 7969822184643240591382) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 136349643374670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 9298023804341949300790) (lf 1990851) (lf 1990851)) (node (lf 8389599329) (lf 1130538758749208632) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 127550328258568) (lf 1543577607)) (node (lf 93091568025196665124454420) (lf 918844288233209928) (lf 7969876246530466807864) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 7896026205547059920926) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 1008922871206674510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777031044682629126) (lf 3408225) (lf 1044953867785797640) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 756690509506084892) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 7822338313941447966760) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664461493) (lf 129752774836236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 139648178307139) (lf 1044943972181000206) (lf 319523)) (node (lf 12953575599) (lf 1116988375301029934) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 900815588220796974) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456473) (lf 1130538756467507222) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400875) (lf 864786796906020910) (lf 7969741127546529169444) (lf 1400875)) (node (lf 48933703852101) (lf 1144050654995529848) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 9371954895824997842998) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 972886381565771846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152082650513412) (lf 3547567) (lf 1062931982679457800) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 1008918479804039244) (lf 9003074058645175894072) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 9371846796239801221150) (lf 117112149942421) (lf 117112149942421)) (node (lf 110621361574202983892762670) (lf 9372062999808240975958) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 119307280507029) (lf 3277173) (lf 738671705165299724) (lf 119307280507029)) (node (lf 516139) (lf 783713206781984798) (lf 516139) (lf 516139)) (node (lf 136903762026697) (lf 9150593959243499175976) (lf 136903762026697) (lf 136903762026697)) (node (lf 113039213253971786519593046) (lf 127553751547918) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 125906229469349) (lf 1008892084880957468) (lf 6789140490831622602772) (lf 125906229469349)) (node (lf 581699) (lf 100065759313974) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 7896026217641687826484) (lf 15101321375) (lf 15101321375)) (node (lf 2089211) (lf 891803996086911014) (lf 2089211) (lf 2089211))) (node (node (lf 15906218155) (lf 963877534721294388) (lf 8781532974780047196196) (lf 15906218155)) (node (lf 118760746303684) (lf 7084333436405832597532) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798663) (lf 9298077853035035983936) (lf 7986798663) (lf 7986798663)) (node (lf 3162383) (lf 138004547862608) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1130538761970434152) (lf 1597573)) (node (lf 1071961176664260774) (lf 1008913531129298998) (lf 9076861023945032040484) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 9298077833243826683932) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835899593) (lf 9298276011418640646208) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3457359) (lf 882806686598234120) (lf 1543675923)) (node (lf 100617327796375) (lf 1135023662652096579) (lf 972886377069412422) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 7379508369780556333096) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 107762541953032) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 89620802109470) (lf 127550328799244) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 954855490180513832) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 9371810775139363586092) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363734) (lf 1130531059751780372) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6715398561535624495238) (lf 878297596123529256) (lf 8781623037976501747732) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 1135017067461705800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 9371900851529957670964) (lf 1892581) (lf 1892581)) (node (lf 1148555359906676926) (lf 101165472284728) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 91262015340552) (lf 1409392645)) (node (lf 16308920467) (lf 963877535526600768) (lf 972868784883367974) (lf 16308920467)) (node (lf 53331750412365) (lf 7084324430306089467934) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 1008918473160114252) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 3178841) (lf 972886377069330440) (lf 117110136316053)) (node (lf 66524279136297) (lf 1144037461594194016) (lf 1108013059601662032) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 8265006128515753967656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028083) (lf 138005219033096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1581215) (lf 10201186371) (lf 891803990382395406) (lf 1581215)) (node (lf 16980091037) (lf 1116987275789402156) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 8264961095818015064110) (lf 8389402717) (lf 8389402717)) (node (lf 8121131113) (lf 891797948437413910) (lf 8121131113) (lf 8121131113))) (node (node (lf 10920940896786378440740) (lf 864785697394393132) (lf 8707745990788493377558) (lf 10920940896786378440740)) (node (lf 1035945575395639430) (lf 1008922874964869204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 8265060179407863906358) (lf 7315726437) (lf 7315726437)) (node (lf 8389402689) (lf 1130522266879852612) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2617368583) (lf 3309881) (lf 738671705165299720) (lf 2617368583)) (node (lf 134702322573477) (lf 963880284506996808) (lf 7969885253729721565240) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 7379562407478526738462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135037413930598572) (lf 1144031961552699470) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87421443301511) (lf 3195235) (lf 1062977062656868360) (lf 87421443301511)) (node (lf 136902151184565) (lf 819740904289386524) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709622509781) (lf 9298077839840896450600) (lf 123709622509781) (lf 123709622509781)) (node (lf 9150688575524852891828) (lf 138005084798988) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368227) (lf 878300893853155356) (lf 118753162035214) (lf 1368227)) (node (lf 17114325175) (lf 864790094702706740) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 8265060175009817395246) (lf 16980353181) (lf 16980353181)) (node (lf 136905641238713) (lf 1130512369127571492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15772000427) (lf 1135002771931029550) (lf 7231952429390097743908) (lf 15772000427)) (node (lf 48933166948361) (lf 8264852999531353325596) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 7527172407557188288576) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 1062958374113345606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3260741) (lf 891802890870751240) (lf 2885787659)) (node (lf 31339772698647) (lf 1144026463994478659) (lf 7969885260326791331908) (lf 31339772698647)) (node (lf 121510330671253) (lf 1144001175227056158) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983726) (lf 9372081019704308629600) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12416393365) (lf 3211639) (lf 882795691481792524) (lf 12416393365)) (node (lf 1548467) (lf 900806797093830686) (lf 1548467) (lf 1548467)) (node (lf 123709622395033) (lf 7084333445201925619756) (lf 123709622395033) (lf 123709622395033)) (node (lf 113039213253971785714155574) (lf 138004682096654) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 8412526040113757855906) (lf 864777994168983582) (lf 8707601874500905631764) (lf 8412526040113757855906)) (node (lf 1630403) (lf 1116992773347541046) (lf 1630403) (lf 1630403)) (node (lf 6510338137) (lf 864790089736650804) (lf 6510338137) (lf 6510338137)) (node (lf 8389566573) (lf 972868789379727398) (lf 8389566573) (lf 8389566573))) (node (node (lf 1062952877763674276) (lf 1116991671687995444) (lf 8560181053094384680996) (lf 1062952877763674276)) (node (lf 127557845983428) (lf 7084369465202851627036) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577798375) (lf 1008911876090347584) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1044953871208480856) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1130537662727225452) (lf 1597575)) (node (lf 1433769) (lf 900825483422752832) (lf 7969822193439333613606) (lf 1433769)) (node (lf 1062970472097464516) (lf 9150539909450900865052) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117020816129425576) (lf 963880277192065096) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 3244369) (lf 1044936275599491080) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1008923977362178134) (lf 8707836089169320017990) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 9297969753449839362088) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 10402529288) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551816850382935736334) (lf 98966986489908) (lf 1044916484389896206) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 1134999475275661352) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 8265096202707324796972) (lf 1827019) (lf 1827019)) (node (lf 9372063017957162926262) (lf 1130534358286712852) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8486322024707295297670) (lf 864783498371137576) (lf 7305649325995941199894) (lf 8486322024707295297670)) (node (lf 1630279) (lf 963882480644571212) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 9371954894725486215220) (lf 1876131) (lf 1876131)) (node (lf 8523849825) (lf 1130531062167699512) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 81365202747400) (lf 4630683653)) (node (lf 64324987412517) (lf 1116998271643877440) (lf 8560262118987189125158) (lf 64324987412517)) (node (lf 6510223439) (lf 7084333437505344225310) (lf 6510223439) (lf 6510223439)) (node (lf 68726792478765) (lf 9298113888429124780108) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230218758660702340) (lf 3342681) (lf 1098987168514752520) (lf 7822230218758660702340)) (node (lf 66524816023593) (lf 1135043458626453624) (lf 9076861052532334362712) (lf 66524816023593)) (node (lf 1777753) (lf 900812289685913640) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 137999849668620) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15100780697) (lf 117657945423939) (lf 1107976775717404686) (lf 15100780697)) (node (lf 4362592303) (lf 819750799894036526) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 7527136368864564609070) (lf 6241820701) (lf 6241820701)) (node (lf 66528305946681) (lf 1044920335768289302) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416524455) (lf 963864884028997667) (lf 1062931982679932950) (lf 12416524455)) (node (lf 57729259987013) (lf 1008923974476496982) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1008906378532208694) (lf 7852630117) (lf 7852630117)) (node (lf 794689) (lf 1130533261996294212) (lf 794689) (lf 794689)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 972858889278226440) (lf 4765048839)) (node (lf 134702591025317) (lf 1135017065582231619) (lf 972878680488017976) (lf 134702591025317)) (node (lf 48933972254741) (lf 7896071241543333707806) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135037413527748780) (lf 8265105231896812109908) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 1108015258624950280) (lf 6715326495144419672198)) (node (lf 136901614182553) (lf 954848893110747164) (lf 136901614182553) (lf 136901614182553)) (node (lf 123709622509769) (lf 1116985074618318888) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440377431) (lf 82471626653710) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 29140078370853) (lf 900827138327379996) (lf 1044953867785797646) (lf 29140078370853)) (node (lf 1581121) (lf 954862087250280500) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 8265096203806836424750) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933496) (lf 1044925283906158628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1417261) (lf 864790088998453300) (lf 8560118002699601379364) (lf 1417261)) (node (lf 57729796874249) (lf 7527028272577902870556) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 9150485886046581620800) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1098987171132375110) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9887797112474035109892) (lf 3211591) (lf 1062939679260966920) (lf 9887797112474035109892)) (node (lf 65424633159703) (lf 116561319460942) (lf 9076689904751377694788) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 9150593953745941037086) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 10401988616) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 972878684850667668) (lf 3342711) (lf 1062939679260966924) (lf 972878684850667668)) (node (lf 1564851) (lf 963857191877132318) (lf 1564851) (lf 1564851)) (node (lf 9150593986187843240088) (lf 8264952087519248678956) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905775538359) (lf 1130485979774369812) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368103) (lf 89620801503262) (lf 8781478922788425629716) (lf 1368103)) (node (lf 46734412161093) (lf 918839887301017664) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 9150449850652492824628) (lf 15101321433) (lf 15101321433)) (node (lf 1139548161054703804) (lf 1062940781927301158) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 61026049777679) (lf 864791188510081078) (lf 1044925280483409956) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 7527136358968959959068) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 7896161332227578953792) (lf 16040911047) (lf 16040911047)) (node (lf 3211543) (lf 1071975468972752984) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 1062977065811017832) (lf 90119)) (node (lf 11142328850567594819598) (lf 107214598160438) (lf 8560262117887677497380) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 9150449837458353291292) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 8265105220901695832128) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789794827) (lf 3457353) (lf 91264834125832) (lf 43432789794827)) (node (lf 101717107957927) (lf 138546787237955) (lf 8560262135479863541828) (lf 101717107957927)) (node (lf 65426915254343) (lf 774711500119310376) (lf 65426915254343) (lf 65426915254343)) (node (lf 7449944145) (lf 137998775795720) (lf 7449944145) (lf 7449944145))) (node (node (lf 1286299) (lf 3416479) (lf 972878680487821324) (lf 1286299)) (node (lf 1466523) (lf 774711505085366312) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 7527136367765052981292) (lf 761939) (lf 761939)) (node (lf 136905775440055) (lf 1130504671472320532) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88859811120685952352403462) (lf 1008895937332641822) (lf 891794095449096212) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 1116998270905679936) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 9371846808334429126708) (lf 827459) (lf 827459)) (node (lf 8523800687) (lf 1130537658029604902) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1099009161364930670) (lf 1597587)) (node (lf 105564794618024) (lf 105558351306816) (lf 7305793449980110340134) (lf 105564794618024)) (node (lf 43435743043599) (lf 9372080982320913285148) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 9150548940839411433544) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3473749) (lf 891820483057057800) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1144031961552699459) (lf 1044953867785797712) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 819747496393097256) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305913909) (lf 138004279394312) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 999903581552459926) (lf 105563317362752) (lf 1071939182068416526) (lf 999903581552459926)) (node (lf 8389107741) (lf 864785696656195628) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 9298167914032467279916) (lf 1728667) (lf 1728667)) (node (lf 66528440393785) (lf 738675561106538518) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31338833174537) (lf 92369916117032) (lf 7231952421693516349462) (lf 31338833174537)) (node (lf 98531217821735768159698950) (lf 116558433779790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 7896071254737473241142) (lf 1990891) (lf 1990891)) (node (lf 1040449) (lf 1098979474550980664) (lf 1040449) (lf 1040449)))) (node (node (node (lf 107763146588293) (lf 3424565) (lf 108856348885000) (lf 107763146588293)) (node (lf 64324987297813) (lf 1144019869408149568) (lf 9076870032243798425638) (lf 64324987297813)) (node (lf 12396644407632502292552) (lf 8264952079822667284510) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639725) (lf 9298276018015710412876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371475) (lf 3539291) (lf 130849266335752) (lf 47830836371475)) (node (lf 101717107974313) (lf 1144052852273938499) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526963769431) (lf 9298059825442386935848) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641205941) (lf 16844980236) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 138549405089916) (lf 1071964470836232206) (lf 1843393)) (node (lf 4228243487) (lf 954858788715397166) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 9150449847353957941294) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 1098963531296833558) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128105521160357) (lf 1135014320024813612) (lf 6789149506826970382372) (lf 128105521160357)) (node (lf 57730333745223) (lf 1135030261601239136) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 9371909859828724056118) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 1130538759554515012) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188972292462395396) (lf 3440961) (lf 828744798566531080) (lf 1188972292462395396)) (node (lf 9002857885867424759972) (lf 954875276826345539) (lf 8781623057767711047736) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 900806792127774750) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449731119) (lf 9150593984532266614870) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 5368823820) (lf 7896026205551422750854)) (node (lf 9150449853405299277976) (lf 1144000077460652060) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136903762043033) (lf 8265105207707556298792) (lf 136903762043033) (lf 136903762043033)) (node (lf 69826975260727) (lf 138001863180302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413531813) (lf 954870333855924252) (lf 1108016358136594446) (lf 99517413531813)) (node (lf 1581245) (lf 1144013271600185396) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 9371954891426951331886) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 1130504672680280102) (lf 1024123) (lf 1024123))) (node (node (lf 11068532865973856059404) (lf 107214463942708) (lf 882795692287361060) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 7084324429206577840156) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 7896125303430559924288) (lf 7986864231) (lf 7986864231)) (node (lf 3244301) (lf 127553751547984) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 1099005862830047336) (lf 1106053)) (node (lf 16040452263) (lf 963877534855512118) (lf 8707908128071660404772) (lf 16040452263)) (node (lf 100344827939107644646129676) (lf 7822338307344378200092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047028777) (lf 9150593972437638709312) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593105863866925062) (lf 3490125) (lf 1071947978161569800) (lf 9961593105863866925062)) (node (lf 101717107859607) (lf 1008922871206674499) (lf 9003074065242245660740) (lf 101717107859607)) (node (lf 65427317907479) (lf 7895990182247599030312) (lf 65427317907479) (lf 65427317907479)) (node (lf 893009) (lf 137999849668616) (lf 893009) (lf 893009))) (node (node (lf 1286173) (lf 3408255) (lf 1044943972181000204) (lf 1286173)) (node (lf 2056347) (lf 900812294651969576) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 8265006130714777223212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323415) (lf 972862741596012564) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005875314855) (lf 1144001175226966046) (lf 1107966880113098772) (lf 127005875314855)) (node (lf 117111747289221) (lf 963880281621315656) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 1144013269854961716) (lf 843811) (lf 843811)) (node (lf 1148555360443678942) (lf 1130511270958104632) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1130538762775740532) (lf 1409359877)) (node (lf 16308936883) (lf 954870336271843392) (lf 891803991053746214) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 7895963155152276619294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 9371954905720602493000) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 3424599) (lf 1062957271447273480) (lf 99516339658901)) (node (lf 66524279136309) (lf 1135030262339436640) (lf 1062977062656868432) (lf 66524279136309)) (node (lf 135804116066455) (lf 7379562412976084877352) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582258228) (lf 138004682096648) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1302681) (lf 109964250251336) (lf 90165322481678) (lf 1302681)) (node (lf 16980091061) (lf 954857689203769388) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8264952088618760306734) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 1130504671606538262) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57728185999397) (lf 1008898681950724136) (lf 8560117995003019984918) (lf 57728185999397)) (node (lf 963880284776317062) (lf 138548666662990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 9371810780636921724982) (lf 1990819) (lf 1990819)) (node (lf 8389599297) (lf 1130512371275055172) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 130849265795080) (lf 2617319431)) (node (lf 93091568025198314593222676) (lf 109956397858883) (lf 8707746009480191049784) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 8264961087021922041886) (lf 16309199059) (lf 16309199059)) (node (lf 130307497500845) (lf 1008923970718318670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044238822162438) (lf 3473761) (lf 1062968266563715080) (lf 10256777044238822162438)) (node (lf 136901614297257) (lf 774704908015599644) (lf 136901614297257) (lf 136901614297257)) (node (lf 12691900403601495457864) (lf 7896125290236420390952) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664330421) (lf 138004547862540) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 139651064201342) (lf 1062958370958917646) (lf 352291)) (node (lf 12953575583) (lf 1135002773810544686) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 9150485876150976970798) (lf 14832803997) (lf 14832803997)) (node (lf 136905775456441) (lf 747687708499165220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154485291) (lf 864786790463569966) (lf 8560036937906308562980) (lf 3154485291)) (node (lf 57729796874309) (lf 1144052854018785404) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 9298276005921082507318) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 1130522267014070342) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728839174) (lf 3178821) (lf 747687700647411720) (lf 1188989886728839174)) (node (lf 9002857885867424645268) (lf 1117004865827602499) (lf 9076861034940148318264) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 8265060166213724373022) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485231) (lf 9372081014206750490710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416393367) (lf 3309941) (lf 747678904554258444) (lf 12416393367)) (node (lf 1007679) (lf 810734804546256926) (lf 1007679) (lf 1007679)) (node (lf 119311307448473) (lf 9298167911833444024360) (lf 119311307448473) (lf 119311307448473)) (node (lf 113039213253971786519593014) (lf 138004279394318) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 125905424130181) (lf 1008913529384468508) (lf 7305649324896429572116) (lf 125905424130181)) (node (lf 614467) (lf 954863186761908278) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 8264961099116549947444) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1130512369261789222) (lf 2056435) (lf 2056435))) (node (node (lf 12684992677) (lf 1008905283517022260) (lf 9002893903664964468772) (lf 12684992677)) (node (lf 127556839325892) (lf 8264925057125391384604) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798631) (lf 9371864829330008408128) (lf 7986798631) (lf 7986798631)) (node (lf 3211535) (lf 138004682096720) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1071986464089030764) (lf 1138823)) (node (lf 11745468585) (lf 1116992771199623222) (lf 7231952430489609371686) (lf 11745468585)) (node (lf 120960038027460) (lf 9371864809538799108124) (lf 120960038027460) (lf 120960038027460)) (node (lf 136904835899561) (lf 9372062987713613070400) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570207763) (lf 3539279) (lf 891813885987192840) (lf 5570207763)) (node (lf 135801968418967) (lf 1144030862041055299) (lf 1044943972181082182) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 7527082322370501181480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 138001863180296) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873428) (lf 86871619690526) (lf 1071984262045827084) (lf 990895282651873428)) (node (lf 4362575917) (lf 963862689435271208) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 8265042159511796252716) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 1062934734143586324) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486322024707362447522) (lf 810740302842593320) (lf 8781695095570539806740) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 1144024266716463176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 8265105214304626065460) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 138001057972280) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 108856348868616) (lf 2483134469)) (node (lf 8929043885775664726162) (lf 1008911880586788928) (lf 1044926379995037734) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 8264916051025648255006) (lf 5436465229) (lf 5436465229)) (node (lf 1941613) (lf 1135019264605536332) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3211609) (lf 1044943972181000200) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 1144037459110920259) (lf 1108015258624950352) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 9298023796645367906344) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641320661) (lf 85222083428364) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1843359) (lf 116559172534356) (lf 91264834125838) (lf 1843359)) (node (lf 9298023808193998979228) (lf 1135001674298916908) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321693) (lf 9297978763947629002798) (lf 6510321693) (lf 6510321693)) (node (lf 8121131065) (lf 1130512368188047382) (lf 8121131065) (lf 8121131065))) (node (node (lf 10920940896786378424328) (lf 864785690951942188) (lf 891795194960723990) (lf 10920940896786378424328)) (node (lf 1646665) (lf 1117009266021957716) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 9298077847537477845046) (lf 7852597349) (lf 7852597349)) (node (lf 991329) (lf 1044942876092203076) (lf 991329) (lf 991329)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 882786895388639240) (lf 4764852231)) (node (lf 103916265447589) (lf 1008916278633300040) (lf 8560181064089500958776) (lf 103916265447589)) (node (lf 1744981) (lf 7527136360068471586846) (lf 1744981) (lf 1744981)) (node (lf 1067481769849749676) (lf 1117015860944044110) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 3309923) (lf 1071984262045827080) (lf 100615582834823)) (node (lf 101716973658265) (lf 864776900563173404) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441764553) (lf 9371864816135868874792) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298262528114529304756) (lf 135250333057036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 878301993364799516) (lf 127550328799246) (lf 1400995)) (node (lf 17114325167) (lf 900818891721736244) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 963865983540903982) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 90170356006948) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745452171) (lf 819754099167117364) (lf 7305739405685070168100) (lf 11745452171)) (node (lf 57729259970569) (lf 9150296715071022415900) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 900825483825446976) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 1130533262130511942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 111062084173963) (lf 3293509) (lf 90165322481672) (lf 111062084173963)) (node (lf 65424767508519) (lf 1144026468625399884) (lf 8560181070686570725444) (lf 65424767508519)) (node (lf 134704470204565) (lf 7896161313535881281566) (lf 134704470204565) (lf 134704470204565)) (node (lf 131407344877742) (lf 9372081032898448162936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14563877013) (lf 3252619) (lf 891802890870751244) (lf 14563877013)) (node (lf 1548459) (lf 918821195603345438) (lf 1548459) (lf 1548459)) (node (lf 136904298930329) (lf 8264925065921484406828) (lf 136904298930329) (lf 136904298930329)) (node (lf 113039213249465437307715638) (lf 134150821412878) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8412490009117514285188) (lf 864780749256523806) (lf 8781388850795878055956) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1135007171857055798) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 7822284277342989189172) (lf 6510321745) (lf 6510321745)) (node (lf 114852565098911132447113276) (lf 1130522264866586662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1433647) (lf 1135014320561684532) (lf 8781541981979301953572) (lf 1433647)) (node (lf 5302231115) (lf 7896026204447548293148) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1116998268757852224) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 1130531064315183192) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1108015258624950299) (lf 1204363)) (node (lf 1581231) (lf 900827140743299136) (lf 8560118003799113007142) (lf 1581231)) (node (lf 129757137707204) (lf 8265105201110486532124) (lf 129757137707204) (lf 129757137707204)) (node (lf 1049465172316979368) (lf 1117002666804363336) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3342673) (lf 1062950674377408520) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1117010363385823299) (lf 8707908146763358076998) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 9371756729744811786280) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 16844980232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 98966247596084) (lf 738672804676943886) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 1144006674530418728) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 8265105209906579554348) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 1098963531162615828) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1384489) (lf 864783491928686632) (lf 738672807629848598) (lf 1384489)) (node (lf 47834058006599) (lf 1008918476918358092) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 9372080995515052818484) (lf 1925351) (lf 1925351)) (node (lf 8523849793) (lf 1062950677531951160) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 90162369511432) (lf 4630814725)) (node (lf 33538930286629) (lf 1116998268757762112) (lf 8707836071577133973542) (lf 33538930286629)) (node (lf 53331750395977) (lf 8264925058224903012382) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389501005) (lf 8265105227498765598796) (lf 8389501005) (lf 8389501005))) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 1107994367903711240) (lf 7822230220957683957892)) (node (lf 11511308765289750364200) (lf 1144050655733727352) (lf 9076861061328427384936) (lf 11511308765289750364200)) (node (lf 53332287348821) (lf 7822320299542938452008) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028069) (lf 101165472088076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1581213) (lf 123155503644739) (lf 1044936275599491086) (lf 1581213)) (node (lf 4362592287) (lf 864786796167823406) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 864786791201767470) (lf 8389369933) (lf 8389369933)) (node (lf 8121032793) (lf 1130531059885998102) (lf 8121032793) (lf 8121032793))) (node (node (lf 15637749927) (lf 963864884029186092) (lf 8560262110191096102934) (lf 15637749927)) (node (lf 40136939708425) (lf 1117010365533585494) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8265096208204882935862) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1071964473856475204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 1044916484389896200) (lf 11208417415)) (node (lf 134702591025301) (lf 1144024269602144328) (lf 1044936275599687736) (lf 134702591025301)) (node (lf 64327403610133) (lf 8265006123018195828766) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 9371909876321398472788) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3309929) (lf 1099009158747635720) (lf 7895918115861830975622)) (node (lf 7084382990303170461848) (lf 963856092365504540) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 136904298930391) (lf 1134999473396236328) (lf 136904298930391) (lf 136904298930391)) (node (lf 69827109511255) (lf 137998775795726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88253503491431971867082756) (lf 918820090991370268) (lf 1071975465952673806) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 963869286505037876) (lf 4362592313) (lf 4362592313)) (node (lf 6510338079) (lf 8265105211006091182126) (lf 6510338079) (lf 6510338079)) (node (lf 1121531563521802424) (lf 1062939682415673380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 24741897609229) (lf 900827139937992756) (lf 8707691955289546227748) (lf 24741897609229)) (node (lf 57730333745161) (lf 756690504540028956) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 9298059838636526469184) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 1130537660177088582) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9887797121270128132100) (lf 3227975) (lf 1071946878649925640) (lf 9887797121270128132100)) (node (lf 93694038668630720082395158) (lf 117658683621454) (lf 972885277557784644) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 9298167906335885885470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7449976937) (lf 16844439560) (lf 7449976937) (lf 7449976937))) (node (node (lf 1269787) (lf 3449251) (lf 1071946878649925644) (lf 1269787)) (node (lf 1564843) (lf 1008893188150919198) (lf 1564843) (lf 1564843)) (node (lf 9150562459341049888920) (lf 7084369473998944649260) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204444672231) (lf 738671711003901972) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30239724216359) (lf 86866653634590) (lf 9076626827968315326484) (lf 30239724216359)) (node (lf 46734412128261) (lf 105563317452864) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305049) (lf 9298023803242437673012) (lf 15101305049) (lf 15101305049)) (node (lf 1139548161054572732) (lf 1130533259983028262) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11142112669538808283150) (lf 878307492667850806) (lf 1062939679261327396) (lf 11142112669538808283150)) (node (lf 1679437) (lf 864776895597117468) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 8265096213702441074752) (lf 16040911015) (lf 16040911015)) (node (lf 3277079) (lf 1130534362850115672) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p32868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc3ec87e10fbe240c43088c90f86221441683a5030a12142448271233e47c4028836d21f24f848978073001a024c073812f01c550b62d386930cee164c3149200a85733a41688b16a84b47c402891fb00de1f844308885284e48142fc8155284a467c14d9429837e066aa13c36d0bda121c1d25425a3e201448fd806f0fc22184442836d284712241d294218bd25074900541f80660e0e1c1840721f15076107933ea837083c0cc541984720afaa0bc73f0c21505613a873b048a4da49e35413801e00742eb941188de0e62a07c5fb0e6a4f14901540d801e0064239825f0179502e1b482e4a813232441654078a3a1052a02c7292409500e9f0806aa80341dc8f891fb079250043a79403034e4762a00d07723e247ec1e483f32801500e8ff8f590e8e480c3ba94010c322c7409a877d0666089aa00c137026a2e443de8b7aa7ff16d430853fd8bf61c7c2d3867ca7f74dd446d53f986d6170c9fbc45b07094fd69d183a4a7e717a402887e127e32184442939b097310a489744b7896e146c25c530580c64c129f7c4db27db113425a53eb8d2e175c2d853e9809644ba967c373259d4f9e02680cf000a01b29f2c27d278d4f8e1db83e30c2216e48f353e1806200b487c53df89122e3a9eec5ed09220e929edd3b700a24f6646f806d054b23243ef42a385460bf415253d78b961d4c31053d58b961d5431053d380a601cc006536d82964db29e3c14d278d20a641493d191ee1fc29e7c4a107654f36008800f01b94f2e0a681a703064f269c7806ca78f179402c8184a78b1a5c3a5871aa7870dd41d653c1829a025413a8185019e20ac137c8e50ffd09ae13782f504d54bce03192f2a77f127c1d648f58b261bb446a890311e94ef69de87b50f5233ca9deccef0f3e33c2072c5170a220d543c940e181ca006407053bb8e064d0232ec09b016d196632e85970cb11e5617d82f30f294ee62a3841e9073239c41c53b78bc618429dac1cf04094ece2ed817a851b18ac33a4289851a0a2418853b195e62bbc1558af0a75f0d4c14e53ad90c223829d5c09b01791c7634b86d48e331c642d0871ca753180c0ce484d91fe21329d3c44f0d3d4e960ab81d300514e8e9c2806ea7433ac43928ea0a71301449c4539f84ee06129cec5f127370db41d1539986da01741d25397904623b647288eca72b08b4188539382aa17fc2d85391830a4e3e33d87d6903f01ac40f938d92061f629c5c67b11b522669ba8898a7130db41d1938780d64e1643d89010fad4e0e1ee83c31d35229647f88a48d3716c43b7869b0a594e061b6814d104e21ec0c286e307494dfe0a580370b7605929bec3e90c354dee0218398a6f317cc30e537786d60e0a9bac90110f54dce28c852b082d05860a58160a6e30dac2dc83cf07054dbe3f38820a6db09042dd803b02c54dae2dc83d30c214da615f88271202213a9b3c6cf0efd4d962b883590f294d8e2a58387082d4d863b6856f0e261e4a9afc103068e022c090535d8d961aec2d8535b8ed615343608782a6b31db41a88794892f125c9abc7cf102939d673a8e130f36384273ac7a70f6639d29aacbc70f662e123c0c5510f0103063b5877f0f021a5c2e885b0817702ec00880c08f8b00343e287c2a6a301849a853538eda1be43c9851b0d3d4d461ba84af0c020ed29a7c3570f2d4d362e68392a697055414781c103354d2698b87dca68f16ec0b0534582aa06f4147819aa6870b443b1534186aa4b9a99fc1550bf206fc0cc533d88ae0e6299dc6f30b0a184299cc2930e354cde1198310a66b152c20d5333845a0a7a998c04301794cbe02184770179214699088508f931f2445c84cea65b026c07147978eda1e5a429c8e510a54cae1b98153008a00a2994c44d0a5923be1f2931c9093174c209839a8013002400088488f971f2c4774ef39dea3bcc2965327a6422372992c5db008a0e5a991c8c910ed21260548849099d4c86481881ea63f1214267531d8bee4c3298dc7a7167101de0868076a63308341048310a62f239445c531586ea0eba986c37507614c161ba930c90234c14408442d885a4c4e3e88816a6231db43ca530f8c5619ca631c7b118c54c3630283b0a617180c0cd530982aa0672983c09b01b94c1648688ca815b02b40598028a607152c23d53018f622f3a97fc37507694bf61ba860507694bee0aa860503391f9e47b87e69127243444952f990ea1fe647287f8a5d7151c20b4849a5d61fda3eac7d510914bde3b58780a5eb240c43852f38c0a066a978c8cb115724344554895900e23323e8c7d1112920de48388368f9f1f3c45752ef90ee232441252ed90e24bae48188b6a5d3211c47f8808901b164c406886ea5cf1db43c852e590e2240c46e46258c561952311c6230b2a1892484c5950b2e19ca3e9c7d312114b8e2fd8716a5c30a9c1828214a5bf055c0ac8310a5bb1dac19986510f054b4619d92d0a5b72194403c907100d21164838844a5b30ddc1bc852c82e305c40fa52d780c20ec296ac1d1065a0c42969c1010a86044a968c22b05014b3e2eb839891a7207433dc901104d19e633c859f0cf5210e3ea88428f831f044698592907f239c41f483d921a20f2966c44d08f924164838904a597218c964c90d10212066468881892172434485480d9202234a3e9c7d310194b1e081855f067e047a962c3f90829) (ReplayFast.packedGroup 6 0x97c36a5437a40a17c40a6805106da50f403487d90fc2240c43088d5110a164c1d293dd0dd21b9436e919f01e62dd49a08bcc8707067c1c191fb033e0144a3d9479239617c4a3e8051286e51069f08068a86f0db43f08861110a5104a1b83a4a8fb09c40289475233e0a4ca3dd205284e21ec48087d700d200cc8f385cd0c3951d6028836d091251d41d24383870647fa9e9d3d3225d0e0ea1e9479239617c4028836d00d21f643f087df0fae240c43088c91202235443887c3110a20b43fd939d074a12141c194410e3648149ee940ba33e03cca0554418b3218721c1c14d04e2061c0fb8383233e0a4c902861d0b2e172c33b920324021a54314859287071214a20809522e203e4a2184ff07d20e0c8f3547980a20db40aa85f92696066c8cf8271052248149ee849128eb21ec440890111ca1f5c3ff942580d2001406753f7834e472c9d1d41d0d02480233ed1fd0cfa17249d1942123f65094390947523b21d5490194792396013ca0187d90fc2240c4308871117a4fda146c28d240151e63a792050bee05549a581c1233e066c245828b05a22c5c9b09467163d51d6a128721284247ec2e480010fb21f843ef890310c2232443888bd105a51d48e5814d009e4fdc901874700e248129fbc5f728ee0f948f3836b00664fdaa3bc37507664dec98f5475a84a17dc1ba815528ea066c30c83b0a6f7115c9bd5475a84247eca12942902aa00043ef88c910aa1c842fb8271058206fc0cc83530f2348147ac941d24021e443c38b1f0f7a0514678542982aa00043ec890310e217dca269428a8e718ac9005425a84a51c68ec945b8bee1724a22c1c90c395096a12920500021f7c464882d288a472ca2cc14d009e01c62f7939e80df18ac32b400180de000403854458bee5112a12d42123f617dc1ba94252396013ca0187d90fbe240c4648871105a2154a2c91d928b6513aa2cd4590e86013c0a685f70b920afc0c282390b1a1c748f3946f87ca186aa12c5f702aa50948ec81c128a70a440cd5425a84247eca128001009a01c48cf87d9095e0a6c481887128a15096a1091fb02aa1d0ca2991fb28061f5c48087fb0fbe232442a87e110c222f43ec890310e20aa4138829b233e0afc11c942523ce0dac38e545f86d600cc1c253a38cfa47f48f880512746472c0a685f128be51a4a1a85f528db01bc3ef88c9105a060c9f9c1f728d64fcc900546b8c5619daa34c051287a1d343ac806b240a47643ef8277119220b4a24545fa3e24f84a2f532d81d64cb2a2fc5f1029a01441b6806b27121f643f087df1206218446488d5110a20b41d29449030607dca2f92050dd2164c31386692402518e2f98676a8bf17c40a6818303ee0db4a3153a38cfa47f4a2f85f902aa47c402893a323f601bc3f08861110a508ea149427240a0db414d9423233d4e8e2fc8155274647c4028943d0e9a1d4c035920524061f842f6869510c223f4a3394610ddd519e3c28787261e4802a32c06f0fc221844429429284e48142fc836d0b920a6c8cf8489074a17a4900862b26f2062433b545fa3fa19f42fc94458b925172a1dc37328754e8e8f8944523b24e8c8e593e10be20534028945f030607dc390836d00d64e243ec87e10fae240c430890111aa22149c0920528c717d4a1c85a70d26164c33486772401517e028945f104d4e8e028836d02aa17e49a581c1233e066c148920527464f72a2fc9010fae01baa22c72100a21d0c8fd943d00d61f843ef87d710c223244808885105a517c8e585f1270248142fa9445287151861389428a8bf172439085f928bb06fc30e538d8e360a6c8cf467da3fa4e3433e53ab81d64eaaa2dc36b00660e149fc845d0e3a480c12f9170a8b309c413a945128af12bc8cf538da71a47fa9bdc45b08be479c9bd9170a8ab201c4095453837e4bcaa28c5f706ea0ecc38d83e50d2e479ca259202a71b17dc1ba938d289f479ca0fc3e507614e36019941f00e21bd69c688708de31bd42c586f0a89b17dc1ba87090e8e0ecc90183e523ce512e01993f8a83f0daca0f5425818617dc1ba83e507662e4c24280fd099e033c09c804308ae024c05f471d80660e149fc84572406172c38e54218bee0dd41f383b08cfb47fc8fe91f1284a47f4028943d00d61f7c464882d0cfa09c4a2491cb284201448fe943d00d61f7c464882d0cfa09c4a2491cb09724e22a16c4fd0a02115c1f4942c8973507425c9200a877010ca1d5449829a17c40c254478bf24d2aa22c6970e6e480aa21c45708e250b61c291e68cfb19f4a1691caa883032ca1fc00d010e44baa16c5f902aa50a233ec051287a01ac3ef88c9105a1f84430888506da05342f8942d240a4f740c2919f04e209dc33e80f323b150f60158033005e50f233ed2050be205341b68f590fb21f843ef890310c2232446a8885105a0e940c28183090a1ba40fb80e10b26189c31492010be619f41ac85710f2550f68b891e708e20dcc2e6943b87d20e62a18c14d04ea4e469c8806ea85b17c40a68051285a09c40c29431104d50b63a6805100de17d4a16543986da05342f88185074a09c4a1bc4850e3550b62f8814d06da1f643f087df1206218446488d5110a20b41d28183090a07dca16871aa86b47c48fd8051240a509ca19c87b286324043eb9402a85f220ca048182a84b47c4a1291cb0be205348fd805106da)) (q (ReplayFast.packedGroup 6 0x163411c871d23ce12e62e6946e870701b40179170851b03dc8b8420da3fa0e0c2c185850b66083414687210cd248142de91ff097247643ac87550f2247ec90191cb0b86013c8f388d50bee17cc8f89201284e121c3c3937c91ab013c0cf861f07ca513c8f845bd851a08342de92030eaa2352334c28d041a1d1ca2692030b7a47fa146c20d033e16cca458669240a083414691cb034e4764027819f23e24e44a3f85f3291248040cf81a723b248140278585273e521c90092050f0e1bdca05539f8b12160c138947d030e4fc44175391a40a013c2d985850b063d648ff85bd0b7e480c8f3861d0b424e448fd9427090e220c43d88c9120223ec3eb939f240a013c138827d233e01a4017917104be03ac171539fa3f61cac379539186e60fa423786d5269a1b441978780a6fb220ca1b86ec8cd308340cf85b327450a36106819f0b6617e430e420d8b1216142c186690e424df48ff939f240a08348e5804f272247643ac8755286a480c1ba85f72806170c3f087df23ce218446483e511fa20b41d98183090a07dc37687850f0e0a329c8c04f04ee4e429a5c82712021f5c000420da73e19a410691d90f2307049a5420da73e19a400087df119221542fc81550e424cfc0df820d033609c43c882c0a83f170c90153f3882214b29cfc6690e4216cc2fa874d0e8e47ec90185c30002479c3f08861117a4e7c8f883e528ed4e7e33480010fbe2324416858326fa47fc9cf91cb009e16240c185f527e54e7e3a691fb00021f8443088850bea0554a1491f100a2508a9c0c6f90b614df633487210b1216142c185bd0b7e480c8f387530e8e1d541b991fb240a476400087e10fbe2184464888511fa20b433e91f107ca4df48e5804f273d4df60aa85f907661214a3086f28cfb0144a1346698b12160c334937d2702481433e91cb009e500c3ef88c9105a061413b9470a703160c334937d284247ec2c4867d2396013ca0187d90fbe240c4648871105a0614138945b28a247642579431233d19f69be85f70cf94df62c4858323e201449be85f90be617d48e59201286a50f49c4806b0fbe2324416866703054df68f8937d286a481402885b3287a01ac3ef88c9105a19f48e5944904ee51129bed1f10cd24df49c0941ea88b51148ec541fa396014433485890b0651b29c6c66724014e060aa91fb23e20144a32537d80a216cca1e806b0fc21f7c43088c9110a20b433e91cb28721a5c90185c326fa479a33ec5b328b919a68ff85bf23ce0dcc33485f7283d19a68ff85bf23ce161c2c191f100a219a42fc85f523964814a1a943d07d201ac3f087d710c22404442938127ba467c0788b928cd301448ff85bf23ce16f490185b30b0e160c33491fb28061f844308885284e481434b85870b061f843ef88611192221441683a528721214244938d239519a60288373287a0fa4237806b07324d343f0801310c222141d2848509fe13ec2a3841b07f24fac90293dd01e2467a1c1d1fd0cfa067c1c185c90cd2513425c91d90eb21d548fd92032696472c027947923ce519c8f885f7291f0f9430f5467870619a4a269205033e12e48ec934b239617bc027875524061a543ac91fb0e42509c2439467110617cc464920111f61e1c37654678706067c334944d097247649a591cb240a17bc027875524061a543ac91fb0e42513ea1384871106232447d94670dd94d2e3aa92030eb247ec90281550bf2066c9a58271233e51d48f88375289e52360269478a8eb17b4a3a44b9a89a481439085c9033e069c8e581550bf2066ca0e82712402187c897804b097247c41ba83e523ce00cc03487e110c223f43c386f1090a0ed2a26c5c9033e17d43a6874f23f647640d384b9239647c40aa819b053651348cf861f10e201341f2890323ce1f6401980688cd30e0c2e4819f0cd2522e2fb861ca757218447e466987064eac90291f100a251fc2fc85f3239619a4a44d1fb284e521643d89010fae5102334c19f034e476490294850cd2521e13e940aa90b09c433446f78bda0db49ee849111061bdca1bc8c911f519a6a1e814d240248142f68051286e01a43f087df10c22324442882d273a19a40c3547f8b92067c30e53ab8b92067c9d1c5f50c3921de0aa819a870747fc1c183750bee4eac390947f240a4e8c8e581a723b21d643aa91fb24061a543ba944f0066116c9fc86ab0f971f2c43b48f3920223ca9d1d3a323fd51fe2fb8375033e1d3c8ec81a7239605540cd870907694eae1c193ab23f617dca3f54838fb201a2a40c5f707ca1734310547f833e44bc025861d0b9a172c8f3920328f300cc9fc93f78dea01a29d5d421070747fc8f8836d07061c849d585dd0bf217cc2fa91cb240248140a681a70c5247643ac875523f6480c24387870d2a23d29d5c72100a2067c9fb91fb097247643a7875528f2481490191cb0bda509c24386950eea21f44418903119223ac47d86ab0d5a1bcc22b845b08be08e413e91e722e2467c02193aa897301441b6819f034e472c0aa8199283a07dc25c9201225e17a41d1887b10fe240447b87d70fe201a4001808ea7ef1d6446ad3f723b10e0e8f891ff033e4fdc8ec947923960e0c2d085950be617d4900862911a951f60fe912e91ab48142f8814d00a20db4a1b91fb284e21f443d8903120223543eb859300d21a54019802f2406479c8b8947b88ee) (ReplayFast.packedGroup 6 0x22d437986ed04e21e143c392010be60724272917106d20b7c12882590e7a08443fbc20b06211cf633a82270c6618ac0fa44e588be133a06ad1fd01aa08321a6c59f0c39035606a912f010e03348e59077000a01241a681c909ca21ec48087d7288241da272d1fb23e2509c90285f527210d368f8943d00d250f42f8836d1eb21f643f0890310c221c4442818b074a480424285f3039218742d985990b2e2424a1686770ad6084499c8792831b1a5c38a40d5819a0192043c00501de03348e580050092467c07d907723e217c41b691fb09120e9443d89010fae01a40178086819b41dc00291f10092017c8cf80cd031a47ec24480d50e421d3c3aa9205240619f42f68695110621ec464890111f622d437687a509a1035602f919f031a47ec8978005038217e48f88049003612247ac8f5701aa01ec001917109ca0b8c172819704a209641a681f70622084c90084fb885251140c544e584e20a44a3a9204831b00143ac943d225e017c8cf81c10bf247c4024801b01ab0db47ac8f5700d21f84430888527ba062c902920105220b8c172819706520d34109831104a208bc8b8871b090a01ea066d1f1233e41dc89780fb23f6122403d808781ea45c203dc02f012a021c0344005a3b247c4024907701aa01ec8fd80052396069c9f89205031a467c066912f0bea47c42f8814d20ee0db402480010fc21f7c43088c9110a20b40c583a52892060c900848504e207dc070946b2801063624484fa819b476483b807b23f6472c0d393f1240a17d4024874300022c6c3f087df043a2184464912f169a221441681fd287218849004005a3b241dc8f880d500f6012400d801d00be467c066872123e247ec2fc907728ba22dc90287472406001430c93e1116e481424480690fc221844429460819b47c483b80d500f606fca26407ba3b2012403d805f239644bc0d39469287a17c40d3836d279601b40fb81fd0fc21f7c9008861119217cc442882d074a01c4a248485240a09c433b85a70e3501eea1e91d906da01248cf88b9239601ec390874d0ea6481490185ed092209e49ee8695284101ee897919f0092003c00c80cd287a0db403487d90fc2240c43088710fca22140c59201031a02e408790f900e601ec03e81dd07fe13941f491e7080e47fc281c5c900dd13960a08502831b507ca2140cda87a01240668068831717a4214939a819b45c404a912f0bf247641b68049003600743ec87e10fae240c430890110e21f0c3fb88850ff64f74902818b07d2479c043848526f6115c1c280a9048a160c2d985bf24064e6c8ff8697085251cc2d840878fae24043fd87e110c222143ec89030f860db41d280cd0742163c043800c831745c404a912f0bf201244958b57001a4f5c34b818d03161c6c5a08485010a033206ad07723b247c402484e500be035406c80d72396069c07891fb27e2481439e87210e8e03a490191d9034e45c4017845f048a01b43f087df10c2232445e885509a61ef4161473da3b241dc0d3912f01e247ec9f892050bea1c6c34b92030e7a03a490185f123b2069c8b8826b005e091462493cb01164e22310c5a70ced13ee1b688ea89cb47c427d8621233e41dc8ec80490036353c8e585f909ca47ec24488b7240a516ca42946186da0e942f49201041e065c3818678a8b747c483b8d4f239651362fc939089cb01248ec9077233e353c8e585f906da50f41f484f909ca13bc03491e70fb21f84481886110e222149ee920501ee4dee8b8937b2406170c2308384a6f7172c34b86d50da21c6c116832f04c918868cf907723b201246a781bf239513ee83b91d923e213ec31048eb834e513245cc1a700da4e3ca1f4621a33e012400e8d4f239617e4a2d91fb28ba1884390800524061d1c90288b784f251d2002c48906da4dec26788b7117222d448188e5120223ac44087dd0ff60e9400080690b06162c00286b1055a033aa2ec5cd0b96479ca469202a8b701248cf8d4f239617e41b6943d27ae01a490187d90fc2240c4308871110a4f74902874d0c4216cc2e691e7070a11841464d4f834e17c4a1844fba33e41dc8ec84fb1a9e47eaa26c5f1289a50fa6a7c489033e0db4024801d00021d0c3f087df10c2232444288bd105a19f41d084cf287e48148e5818b225e353c30b874726f6480a6a7cd4f025e022c63444fb81ee13eaa1fc275289113ee024919f06da067c83b943d00da1f84430888527ba48143a687d712021fec3ec89030fee1f0c8ec9171012a516c054845709f60e941d080cd0b1e50fa27dc485028a13eaa2dc74d0bea091490185cb0c3522ee1b588ba841b083483b53ab82aa4bca241c0710d2a1bcc9d5882e88ff11fc28984829177117401e84cf116e22ec48188c910e223ec1c285850de54fc602e93f0a8af1f2c3584b57a2e24764901826b048a2d5aa28c709096d513e1b98398a89b19a41d25445811e4f4443f54378b2e19daa1ac5230a3a12c2a14c9010ff516262c48583284709d40c25421910650dc379541f88e211cca0f91e6a817128c14980e0a813097c23986d4a7e3509c3348070a73f3d649b2871880e305340384e6d84ee09d4a2b92048e571cac736480d8c5220329c8c61d0c4617341f6537d890a1c6246ac5f706ea0f9c9e747918b461694014471d86da09f49ee94490cd3502444145bd809e05342fa8185057e))) (q (q (ReplayFast.packedGroup 6 0xa44301871b032e1a7498c836501f60b9234bd07700a200148ec9401239650648cf869709461214902873104ee4cea34bd4012396476483b8051285a1f7c34b88c9240a20b4038542da0ee0144a014697829a00142f1836d0fc21f7c43088c9110a238441683a3030a060c13881f70d2e4ffc8ff938d8cce48042fd946a8d2f1a5c2fd938ca83341dc02880050bc650c2a00d07700a200142f1836d288a50648ec907700a20014a00919f00be510490287310ddf510c0aa80050bc60db444288e111fa0e8ca1293b7033206542c285ff04e250b43775401a83247640029401240a1cc42488ce9198213e458b5401a3b241dc02894010c0600142f1888511c25094897818b24022d5c9ff946b23fd506683b8051000a178c1b69419288b1214a1cd4330749506600286090396476483b8051283250e4a21c8610fc2500aa20c005285650f6107943aa873017c0aa80050bc60db444288e111fa0e8ca12942b240a1cc49db93ff0b0a47fca1c819d0bfe50ee3429200a87309c40c786ef28d650b63319200a857017c0aa829b2751506683b941900015096107912f0316480234bc0050e421cec38d86972405506683b91d9233e001430481cb00a20db43f087df10c2232444288e110aa4f749028603284a4edc2d985b70b72480c8f387490d2e11bc38d86d504e25062a12c0050e82476299dc5e5029a0614417886125e7238447e933a91ab00141ef815525e6312413888d5233e502e43087e110064f9aa00c8610fc2000239fc73f0009235647e88e1000a09c414892050bc21cbc99d40a9809a16f405488d4a7e316dc39c93b6a65f4dac30891e70b6e480c12f932e9893055462453d7800a05549798291240a1cbc245942a9c6318041ba8e30a75b472c2f29430a72312241d2537b80c20eca9b4c375000a2c3c1eb91e708e2010c1cc859507594ce603083aea5fb11c407c84fea5af47641ba8005233e47f41d986010c0a4814151873104f232b28fec00500c6504c8e594152405329e0278ca702aa472a718c063076922be28788af11fe230a6a7c7290009329e027804d2396467c624c28f25e52d5e3a080049257237c46487df00011cd62db8735276d23c62db8723276d23ae34b85d728f5238e30194528e8716dc90145bd805e01aa1d8c06325f90a3697293b6819b4eb43f04005819a00141db91fd0bee0dd42de9077051a47f43a1874f240a0ec413e85ef029a01643aa92030d2a1c843ac91fb09161bcc47c88e5105606140cf80cd0bee00141db83d523ce173430f48d5812a033a3a1d1fd000a0edc3a18622909f018446a4743a3fa072414645bda5ae467a255c37500c212bc1d943b1a3fa03342fb8375000a0edc1d891ca894b01649e0428d8b7a472c8ec80cd06ea00141db91fd20ee013c0d3828d11c6003c030919f04ea129490285ef095647ec24583d509064f048f3920322e2173425cc477073112ae0d38721009e01c44138901109e0b04417886111fa17bc3a992030d2a1e9c37744a591c6006c007828d20ee47f406685f706ea00141db8f591eae1d348fd83d523ce17341cc83970a9612e425284ab0df614b41fc85b0897303341ba91fd000a0edc25c428d8b7a472c8ec9077009e033400291fd11c601848cf82750e8617342e591e724060f548fd88eb240a0a8c3938599051a2dd2475c00523fa17348f383d523f603342fb8375076e4efa3a1c0cd23fa17dc3a180048907069c02785ef0e4e120a471c0cd000a0edc98e91fc8b7b47f406685f706ea00141db83b180c60ec22ccc2450e4e215a066d1f1000a47f406685990eb216f22ccd1f1000a16f4066872123e247f43a687530b3241da45cc7871b1d22de2e184610d611666901920523b200148fe8051077e479c2e6820d22e2091442b91cb0bf2166242bc1a704ee4da40384599800a0edc8fe81bf0c3d033606685988fdb24043f640cda3fa00141db80cc8ff723dc471478b81e6502a2ccd1f1000a16642dec5bd23f516662cc9076841b17341064599a3e216648e591fd23b2069ca1e805d0f1617d4902873d00e11e2e8f891fd000a0efc8f385cd0e870edc30d473d904e24043eb80668e6f20bc358886111e116f61e490768b3347f400283b7037e188a106c47128750356486885705e102a63ff88e50fb900168fe820d0092001403180612396467c83b80a901aa1c843ac874f0eaa47ec902920304fa17bc24586950de623e447e88e510c21f74401942481ab02a483b8061233e17dc06a91fb0392517430e40d587ce03360e486228153018c8e5814d20ee01848cf804923b2069c13a80a900c2018c8e5907723b2069c024912f019a467c00e80d50bde481413a85eb24023d5c0fb86790e021c0c3c5878d024e12e430c8ca7011630aa25cc5f70759035613a81a7029a17dc0c288271056240447287d70ffe01b49f38033090a479c1f283ac819b472c8ec81a7233e09d406685830bde481406a91fb0422479c019806d0fb21f7c48188c910e220b442a87430b7908462fb84b881ab47642fb8f5907ce127c30d85990b96172438a871b240647fc1aa829d05ea1cdc3ba877d1c6103360d39430815300049c78180810f025422e803d015100168fe820d000a47c47ac8f5720ee03348e585f1010e035439087590e9e1d548fd9205240619f42438695110621ec464890111f6) (ReplayFast.packedGroup 6 0x2a40ce84a7095e12b490285e111e20eae8f383ab099f237c46487df28050eae02180051eb23d5c30893ff0b6616dc8ff920308ee0e6c42493f2833b47641da800501e647ec3a283a320ee18248cf86ef240a06741d580632396072c7368cc50e12328a0cec3a3000a03cc8fd91d90e8a0ed483b919f0dde4814267860106ea15b428085df0bca48048e5820f033a1c4c33a862b0d2d140600288f10a02479a2b6c92b20ed133e8ec80050c1205548e581cb1cda26cc384899a815347641da80f323f641dc0028745074612148b885bd0fc2218445e88e111fa134405484af240a1784308858509731e9437640a98746121407991fb20ee476400291710b7a1f7c464882d076a467c3778729015248148e5827102aa4eac031821d27510ed683b8005074612148f8836d0bc60144a1c43a381e647ec83b8005099e2c3c45a83a3240a17841da80eb013612e40308b57265a472c138814d009e0614417886111c24cba25cc3b5000a0e8c90285e1116a2c3c26780f323f641dc30491f107e60144a138487110629547138cc111920b3c46f932d26d618449f8800f23ce16cc25c9202876b22d483b80f323f60e8c90291710ada47c40308375000a0ed4979c5fd28752d5e0de8c488adb0144a1393850b790e8e45a8b0f099e41dc149856d22e24cb4024806100be47c48e583a3280515b626788b505262c3c83b80050ada47c43008061278a4d1490191cb0b6e17940278611019a16f22b6c02f000a01449ed85bd0b6e0e8c901856d239522d68cf84cf16ae472c587907701e647ec02688b5000138c696d8360916b00142f287e10fbe218446488e1105a18449f285b7240a22d49014b5781e647ec26780050c1206f49eb91f107e612246604b0f81e61cfc8fd48b5800a15b48e585e50fc21f7c43088c9110a20b49e38271278a18048f8878b86da4e422b6c60305224f12267c0f323f641dc002860923b21d142678375116a1e2c8e581cb0bca013c2b68b57240a18045874b57a0ee013c9a58070961f00148fd88f123ce24ac28080e9123123c601993d926d515b683b878b2396013c00285e5029a18240e584cf116a01841ba80f323f647643a291710b7a1f843ef886111922384416936b030a01c48f38271240a18042b68025123204bc07348b5a0ee4764002919f009a1e2c9d646ef89161bba3c5c3b1099d15b63f0886111c21406002861127fe16dc8ff920327d618aca1d44cf81e647ec83b91d9000a1d1430491f107e60144280919f099e48142b691cb03962c3c1d185bd01d245c21d1c14d000a178c1b687e10fbe2184464888511c220b41d193ff030647fc0fb938c899f014400285e30e8a509c243888310f62954464890111be1f5c45a861126d601b426785b323ce00ac99e456da0ee47c4028942b28665092280d1f101e647ec244856c870748042148e1c81e741dc002850101e6121424f84a1240a467c02686ef23b21e2c4389443070521c6138827d239606f49d5478b800a03cc280849f28091bbe398827928160e0e2f092f281e7140483b86ef01e6013c65381bd239503ce377850120ee00145ab919f10e21e2c47892050bc20e0c03080f3000a4cb4138828f239605340c2882f10c2238430893e30b6e507c901875709fd23c63c5850116ae467c03086ef20ee00143008293278a4d149969203239645c42db85e5005e18449728e308f170014a02872116ae467c3778f590f160a4c38c940f26c921c62808b57233e018437780f306ea41dc00287d90fc21f7c478890310c223248e5887111c220b40a685e5030a09c499680e322e200440178e31240a353c30893e30b6616dc2dc92032822479a718c061265a45c4002860109564f141f1920323ce16dc230838586d60e125abd4310dde140400287e10fbe218446488e1105a23c48e5814d0bca4f940c193c7240a09c430093c5240616dc308940f283123c63778501000a05540318605037a209ea1e81988ddf41dc9f491d90dde500c83b46efa0ee4fa42808375000a1f843ef88611192238441686ef00c2209c90285e10e6201c49f191cb0c0a0eca413c0050c0212ac5ab93e30bbe1794900942f23951d0e0a681848ddf1f7c464882d0fc22184470850106ea00148cf8b570e52472c03186050dde0ecc90285e127c51ca60a685e528451bbe71885008d2f1a2c8ff4501a0ee00148f8836d0bc60144a2285008adb00142f1836d20ee01449fa4501a3e250b437791cb029a47c434b8729233e03cc3a1920520ee014400285e306da18247ac87e10fbe2184464888511c220b41d188f1030a060c901827103ee199c3ab850101c248042b6867906b21e4a377c82723e21a5c394919f0e86481483b8051037a017c37748278e86353c90245018a0213f423783ee8e531d0c90291f10d2e41dc028836d000a1c749ee84912396220c0de88c911be23c490187570e5233a23a1d1f10d2e41dc02880050bc61d443a18293273e17eca07871b278a169c90185b7276e236c4808827285e472c0a6818303ee19daa17c20f28554e7e34b878b0ea20a4c9cf5401829a062c0fe942e8e8747c434b919f2802472c3a19431800241da3a1c14d0d2e41dc02880050bc61f843ef88611192238441693c7030609c4a0c85fb281e4f143a193b6a83351f4900540fa81e0012a00c7511eb23d5c0aa81bd2677)) (q (ReplayFast.packedGroup 6 0x1fae43087ea8fc321843f048839192220a3f4c8c90fd12236473888c910f239c443483391ce20ca04cc8ff0131211e47f884690ab241c42a47c7920e1f1a444c90711112166486885890f7239447c487191ee22723f2c9030fc91efe48087be8b2723642c9485f91ae164a287c8c70a1d2176461850e90b723142874859917e143a42ac8c10a1d0bc642f82f09093216c17847f390ba0bc23e3c85905e102663f98098801b1f1c00647bf8f7e00323e6c7cd001920be2f8805d104f108c9cd48038bfa4f0a0c5c0570315200602e94488cfb0f2433e47ff82a64eca3f8c76f274d1f7e02e939c8f2b15ac3ca47818ed61e023e1c56526bd1e4e0d7936c8f1f0dcc9a6478380be4d1234fc76f0d3d076e0ab81da8eff1db43c7477d8eda1e4a0ccc1550331065e0aa819687fb0ddc1fe4117820e045a0bdc15302f505e60a9817882eb054c0ba417782a605da0cac15503290e561b9839487370dcc1cd46358ee218d23bdc76b0efd1cfe3b5877c8e7b1dac3bd43b386ea0eca11bc159046d11561bc8454824f042409347298ed61e0a1cbc373072d0e4e1b9839280f7017c03d44ab8c0212aa378c05f288d1bbe1aa93608d2f1db49b245df80c64bea2b6c373264914062a892dc899f0c1417f829e897300a42d18198830b113425840a98bca05340548184895b4fe497684d2875f0dd424283ae894f17f498643ad90c220ba1c1c1a90e5109662fd862b0b6109460d49414833706a4398807101534e2c308407b82aa0a6c9854005800a41dc054819f0366476403d8051194e47c203dc00520ee02a40d591cb033e055403d80630c0a209a03dc00523e2178c1b69077079601ec2429485074902463c38bb080f7001483b91f1079602a40d591cb02aa06cc8ec819f00f60a3c02f819b032a17fca129201225e21fc21488f70fe203bc0029077015206ac8e5819f00be05540d991d9051e065489781f701c20464048407b800a41dc8f883cb015206cc8ec8609233e01ec8b884a7000a467c03d917120ee02a40d991d9070603e4a069203003247c41e585e306da06ac8e5819f1eb23d5c1d684712662094412c9319095a0a4490293dd09221c8c34a8883177e232427988fb09722ef2148c1550522180c0cb44ad81f22e3c97e84910ea248121d6d077000a02a40d991d9233e01ec8b880f923e20f2c30483ef171e0eb424892048707467c03d9171000a41dc8f883cb015206cc8ec86090706129e8fd83f301ea4f7a1c1d077000a02a40d991d900f645c407c91f106da0f2c0cf81ab239603cc90293dd110223943ff849102aa18245c783ef08e2010c1c1819504e2033c04980bd0596353c5df4383a3e2001483b80a90356472c107912f240210a45d4407b800a41dc8f883cb015206ac8e58155036647640cf8609225e01ec90282910c060eb40cb91fb07e6083c244838280f7001483b912f0796124403d43ad800a41dc05481ab239605540d991d9033e3d647ab875126750e6643d89010fae01a2079c15511c502a683b800501520edc1eb83cb07be479c8f891fb06e603cc024804f009a472c8cf8605279d03ce83b800501520f5c8f3837307be47ec1e591f1076e03cc253847100860e642ce85950ba6175c8ff9203075a121424f84a1240a467c2f088710e461a5437988f911ca20ac9e391cb0cfe06f4031941b2401129e83b800501520f5c8f3837307be47ec1e591f1076e129c250806125e60eca253d07722e200bc079800501520f7c8fd83cb23e20edc8cf8095094e121424f920510e2033c3ff88e510564f1c98291ca894f001483b80a907be47ec1e591f107ae479c1db84a7240a12b403191cb0e7a4f92256c00520ee02a41e591f1076e0f5c8f38373075d129e1b983b58c024efa079d077000a02a41eb91e706e60f7c8fd83cb23e20edc079847100860e642ca83b5233e12849bd43b5a0ee001405483d723ce0dcc1ef91fb01e611c41db80430732175c9018595079647c48ec83b5090a127c90282790906472c247c06326190ed683b800501520f5c8f3837307be47ec0798471076e010c1cc8595079647c430483b300c6072c07b936881e702a41db9077000a0f5c8f383cb23e20f7c8fd837301e6128499c40f3a3b241dc8b880a9076e00141eb91e7079647c41ef91fb01e6467c04a83b5090a127c9028279019e200c4008861119223f442a86f1091b1e9c16043b581520edc0029077079647c48ec917107ae479c1ef91fb233e47f41b98609076617743008605240a0a8c8e581cb04f216649e092d71616123424784f709e232ac65485310af6118c1d5c8cd0747241c45140f386e6001439d873124064814a09849f0c020eca054d0770a02472c02780050a02472c2f283b506ea0e8c07991fb20ee1cfc2ef91710152467c25384ad07560014267936a8153177c8b8907701e647ec054850123961cfc00285e511e2479c2b686110b6e480c9f0806d0fbe232441693e5240a1d2c47545dfa0ee03cc8fd83a3076a14048e5873f000a179424285bd0fc2218445e88e111fa134430885850bbe467c25784b92409177e83b80f323f614048e5873f000a17942de87e110c2238430890f9029a161c3ec89030f8600bc04a93d28a030ed405483a3090a03cc8fd9077037a23520cec03300d902a683b93e923b20ed41ba80f323f641dc00287450746) (ReplayFast.packedGroup 6 0x437402581ef248a466401781c724de069c0338085238a1f5c9ba87d925ea4c2c95f808d25224adc1e8882f254a213c95e88d708064462046d2b7233207bc922814d21ba00bc8b281c724de069c02580670fae19ec3a1930b257e4e3490a87d9264209040b185872582032c98c8317030607e48118273203e07ec3f9883903ce01cc3df809710921f3c1599369258617342f987dd262e1fb49ba80850b1e186c3a992bd0af20f6c268882f093215842b1808c819709042e692c10be61f7442987d726ea0b0c95b872101954e362e692c10be64374017804b00ce1f5c9ba81c50c3e163c95b40cb8b1e186a042c7d7285219ec3ec814d25ba09d404a858d0302021406553198482057a0e3d199038e4afc985c691256d40962d985bb0b6e48549618045274d134e2ed939e838f07bc92290dd038e48540d1802f22ca012c03381c926161f5c9ba87d925ea07bc922916509a639b69528ca7905e4ada269c4d3257a1d641f3862289a7437401784d30b66173465344d3a58217cc9bc861f0eaa0f9496193f92521071e96090dd005e459402585cf038e4c2c9bc87210eb21d5495e92c308be01a43ee931709a615e495b4ca7a2e24a42413c04126f511ce86e803308ae11cc98c83848b1f437402583b707ca209c952448f80821764131817887430f8c65343658bb601141cd41efa2ca07bc1b242578c66076a0f7d2c1041e17fca1b92c1041e17fc0cf819900be018c007819721ba409481081ef257e06cc0d8926f242a0a2c143825683df4a940cf90dd00964b048129021091e4de4736926f035a48540bb817903de07ac116831106aa19e2063d39b074202342c780c69cdb1c848e292a521ba4e343ac82d1059a4af425b8489170601a43de8e6d0fb90d96960820f0bfe45941b292bf283a06fc007806300be065c95291c5091e4f043ee885326724de439086770cf218cc1aa93c524de1d6416892bd096e122458b53c584e20aa415082c105ea08b41ae817903ea089a99cd4372581123e86e83b7077e4ce430f4365a58217fc8b290dd06ca4f041db83cb091e4a929e0d0dd275244621b2d2c1041e17fc86e916500961f5c9ba8365242a06e40cc8063254a0f2c2f1939b08464ada1b2d2c1041e43742ff85bb00621f64990816304720d94937936925861e4c8cc93c1254a177c03192c125fe1bbc33c53c1854a237c96090dd07964edc3908745257a19dc23993bf8b4e165c36a43658fb24c8486e8031113a0774960820f0bfe409481081bd032e0a2c1438677044e18cc1b28310a7670a949d6c02d00d54ea6016804b00d54e9e0e1825d02f14e7e022944ea73b0f7495b53918086240a477c8ef25214e3686e802b006200bc90a919926f7071c2e7936d84b605e29b4c2430b8a058a9b3c7b3198d4d962e388f0a5834b0495b53618cce060a960c68925814c962f4802d26494d7e1fc8634a69b17dc30f5347845a0a829a2c8790fc201aa987d30f21b94cf642882bea67717dc1f293d4a6731734948532f8bd6013c0fe806b271e060a996c5e9264b10849c4531987aa4af2985d0dd264a4af43ac931926164a92992d0dd07b64ada98cd0dd29024a44987c3d1256d4c2e1e292b6a5fb100c95b439787ca0e5a97dc6050331095e0bc817704ae07ac18852f3805a4b82976c5e900a200b4210839927354b86025839903154b7602c82750e854b5e116835305414b4628884b4a59f1654986517188ba0e12651c5db02f122062ed81768f931f24440441f82c64852006c03d06d6025400680868833106428a841e91af00f48b8428d8b720a3446b4b8f971e122465140cb812a032a3c5c05b0f15483635a85b0a40b04640a448bb8e6622ea901c69527f21bcc43d8874a34311742bc91a0a403203c08a51ff845a09928fec603033147ee0ec85b0a3e322649cd51e788ee0e6a486c90d233947663648478a39717cc8d1c5c90c39468626992ed0701467e3ef8899088d45c622e8380a25f172c87cc5f50e8e187283bc5470b013d661aa83109eab509c2438f549eaf152439e4f55910239b698b84d0870701641c1489f84be11e23f5c7eb113d389e42c8804818f031c3e24d4f8b6e1cec30848d78072235a654c5c30709329e238944e994712449064b8fa342121c8d14b57884632f2587c27511c1295628d8580831b17d43a3818c921b122424591f8920f01cc3e2490388ee4b3a480c571024d23fe2b5858091f70fec03b48f99ea63d5429648f786a64b82478c40326ed23ae2e4861e91cf1d4c24048e58bc64e6a471c5fd076523863ef88d98cd2200246bc40326e123562f9930e91a3108c21091329053023c41481829193083c2ff8198801b1fe400648c78c0a0eca042c0850f89231602793ca91870f2c9ed419b8bca066a460c5e92801215e02788568def016c37b448384ee120a2ccc04f0b31162602c8588917f0dcc9f548bd8eae502238ec05d0e3922d61b693dc91470174a1f489d82964d1a447c76b26cd044e0808112823b040c08e4121820604823bbc7670eed05960a5816482bf052c0af41638296058a08ac10102290446080811087030dac1c0486d85564b42091c1030245047e081811e830f05340c34181829a06021d2c36d0749060e0a681828f131da43c443a186da0e821d3c36d074d206e436881a901f21b4407486191a2223a3e6c8610f99)))) (q (q (q (ReplayFast.packedGroup 6 0x6ee17c83070bf206ec30e841f279621dc3618041059609a29f8c031005a3aea9f5d2150ce5098e0208262a70f01449c3867ca7d31df49f1c5f30ce51976021865ca7bf18ac9c9489f8216041c28c85270172227c05b53dd8c564c429edc1a700d94f5e360877a8f23042c0868790a7ab1dec32c5345a68a4dda9e9ce95008a3a229e7c28f27994f2e085810d02ee054c2cd8028911f1534197888e8f93121c3e49426a78b09740ba53c180f2045216bc2d701f9219e21a853300f20454268939c909b2134433539f8ee218c4296426384c64ce29cec53308194e3635e86cd0b610ba62d085950da907a69c8811683cb07a417481e4a70b4a0486183bf252d4dee2a786c1267b0cd43bd51658aaa4592907d07d241e06ac8e853398bb205ea98ec357262b1c04987c56f0ef94c2e0c482a287fb00a42d583fca5fb15ac961c35726214b063018196a57f1aa412552bd86564bda95bc1cf02fe0802102c1cf01160812127c31d02ba0aec12745878baa05da217c08b040a161c217409d8d3a0272952c0d5106a078a948c6c304cd49be8e28204a48b17540ba52158e061df28e2c819108146962ec85d50e5146660e781e6a2cb0cd497b440d87ee103288cc6c30ef501be2e8806ea1bb06449d749038a920ccc2b5835525ee1df4988864712054196360901ea04b147420d50238ba6513a3eac24b0faa22a280fc3330a921dea736c3f7081132a605a847c902b213440a4ca78bfe065a481c5fb018123be40788a8824715940458122912f0fdc217484980c24c1a421d313085d1fce30093c28fbb113423c47cf914a118a310c5f30c3d163e2fc81968b0f210c44b44d1911a202a23ac5d902e911ce446840c88b3030c36c82a0883f173c0ba439580c24c52170c2e1072a017402d9064872b0b84842805920d10b86026804f00a2469211fc04f079217c40369385074907ee2e6948e83f34da4121933c838f172c2e6928e830317c40c1409d813a08da092c205107e1fca07cc3590ae21df2066c56b0ef9032e39c84e4811b11846544085a1ba07bc9228085011a068c06580412429023604280f901ea03e406690dd22ca012c0469291006601ac15288df0fae19ec0f79245024a1d0c1388181257e16e43088721038e0da417041c781f2033486e916500960234948803300d61f6499080850472096c20f418183de491486e9165009603340469291006601ac3eb867b024a1d0c13880f90fb24c8497a8085104e06040e4921505c6171c11c8162824b03e406690dd22ca012c0469291006601ac3ec932125ea02140f792450b06179495f8827242a058c11c8125030207241714181a1ba00cc3ac8755257a4fe496141258b0643740469291006603348b2804b00d61f6499080f9010a07bc92285e5257e209c90a816103ba17743eb867b04e206040fb81c9044e4ce4166861c81f3033486e916500960234948803300d61f5c33d87d926424bd41b58085014607bc922814d203e408c937812501f209c4151829f04621d0c400818109a2030c114822d0b06179495281f903f60e1495f8457109e02f495e804108b2446490a807302c608fc0e340f98b0e188423a80850136033486e916500960234948803300d61f6497a858f254a018407184a1257a4fe4961839501f211cc09480ba8b1f033486e916500960234948803300d61f5c0f7924526ea329a2c4c5e50e8a4daa2c3d26f019a43748b2804b011a4a44019806b0fae19ec3ec92f503de163c92241258c4249bc06690dd22ca012c0469291006601ac3eb867b0fb24bd40f79245024a09c43a185830b0d04962c491c5024a11d22c4c0cd21ba4594025808d252200cc03587d70cf61f6497a81ef0b124912310d26f019a43748b2804b011a4a44019806b0fae19ec3ec92f503de4914268858fa38a16262c48587a6ee4bf488c44d181d2021223ac0850136033486e916500960234948803300d61f5c9ba81ef248a03740708061090a4a942f883a481f30e5406690dd22ca012c0469291006601ac3ec9321010a08e407c4395811a4a4404285c70b72485495f81c5091d071e42480990f8903e60b1826324290336046930f252102360469118819702140f7924521ba068c0d381ab242a49bc9bd92be811b021402181ef248a459486e808d257e06ac2f280cb12064b0c2db80f9257a0f7c39c93a9019a184207cc08d257e021402180cb12064b0c2db81ef248a43740d5916500e600b40258471289e0e542ed83ff242a03e43ec939d00d503e686e802d0fca4c8403e936902c6043c937823901f202ea065c1ef248a437404692bf035645941db93a90fae4dd406592bd07c639b2065c1ef248a437404692bf0bca45940d583b727521f5c33d804b0e860a9446f81c7019649ba236c5a10c41071e0f792450bca43740d58085008609d43a291c50c22026c2dd85b7242a4b0c131847701d202f2065c1ef248a43748b2808d257e17940d593a9054a237c8129416811b021410692bd21ba023495283c922ca00b40f7924500964adc1cc882e811b1734042820d258217cc02183e5289e11b4046851d263a4f0c03084b4811b02142e6804307ca513c23a841b072d02160f7924521ba45940259199005e071c93781a700ce1f6404292f5238a02342c185f10bca4a9495f8061109e4af44778097805e0f548b8408da2ca) (ReplayFast.packedGroup 6 0x1cbca2586950f9500360258073001a3edc7e1942301964d24034434d8a42149c25a802b27a63a847408e791d0a39f4759836b010e117404a807300a6122c3fa8a890f7d0a3e08585210a4e042402f807b051e312425880e6814b02941a68bdf1e810d367488c871d4902960cf879300820114754819f001e232401580a4808f067c29582f90a320c1c02383e70baa1e4c0f88041008a05d420b8269069a3034754434d8fde1d4c1a64ea99d523a9474681a91d213036295851907ce067c3c98045082e00ac0078041008e23240dd80a59e2e30340528f9503663f9a606cfa30366402a052cc0d084a0292606ceed03663b8a052c52b0a32105c083804b1ee23b247db8f1300e6100c1b583d114c2303403480a50fb13dc60d98ebf1f1a100c2dc942e837707c42ea81bb0cb10f9e023819f05f2148418083071eba3dc474e8e891cfa3a446438ea50b9223c42fc83e70c3a3a643a6875308463d7c3cb8eb304ce3ac475687870486363a7b8c0471eba3dc47ca8f5f0d123e8a7b8c0471eba06b40028f5f0d123d827aecf5d1d123a340d08e90808f067c023800f0f263dc42e494010eb218742fc8f7d1d3a1a247564f7d8f221a243ed4f71833e011c0078793117b3b347af88bc8fb73e040d18f608f2300140d18f70808f067c08582f90a3204343ed804703e24cac9e2937327a9011e3ed819f05f214647be87590c4618741f485a10b3e1e449b980470ca53df6766819f119222f645e8f179d3a3a943438eac917b506c45e86891fcd22f60d886870009011e3bd88bd008d1f6e0cf85950b2e174c2e485d526e63b340cc821b0fb53b3678b8ecd1d491f2e3e588b69ebf17fc107946a9de307c432a4ea99d523bc27aecf5d035a069c7a74f5d9eca068c7a84f419f3606c47a84bdf83662f7a78bcf171ef2068c7ae4f17835606c47a74ef19f3606ac7b24ecd9d1a06947444ea98366069c7bc4c87835e06cc7444bdf9d4a06b47ae48f18bf223aa469c10b021a282c5078028909f10a46c5481f8e9e4e8a3f7c5c90cad1fb62e4934c8fb70be428c86590cae17443bd47c98bf619da3c9c1f10b0d01f603e8fea8f1f1ccc3e443978bb24e9a0f7c7e70fb5071e469816080fb01f476641bd821604340aa80630051031e40f816080fb01f4778408f834601aa03ecea9038e00b402580730a56146420d81bd1f3e031c80b842503de023c97a87e5072e1e3c0d990070f263eec1b5840307a229849bb807d00fe170c05281dd2036098c78b47938ada0edc1f292e11fa91e3e29585190836042c0868ccb08063eec2b6932b076e018c9928fd4872f0c2c17c810703ea3d7c0d68ccb17be01e464341ef837e1a1c80340c7837a3e7c0e3802d00e6042c0838397018e067c0dc81bf27523d7c80387d90b764bd4990816326ca4da43c982391f76406c78b804308ee02fa063c20f0096232497d805f1faa3d041b6842300d21f643eb93750fda031a0dec1c7005a06f40f781c7005a405c34390070f1e1f1637885f90a42149c03180f3261a4bfc1f384b48f1f3f541e292e08f07017c147819483df06f402583970bfe083c3c192fb05223d047ea81ef073222d2047c87d0fde012c212808f03ee4bec7ea83c50315071e016804b00e614ac28c841b1efa05344278f41038e067c0d3942d03463e7c7af88270b9e3c5ca1980950f1e1f143ec87ef2872023c21290168f1f0db41b58fd523423eea0e3cf7d009601cc4149017072e4ea49c781c6872f14ac28c841b076e0f141ee83d107b63f548038fbb1ff217341cb878f001e238c26c8210838f01cc0258f7d1052405c4278f41029a00b4295851908360c0418393a90fb21f5c97a932126ea20bc7ea85fd27a21d0c9e3858d0bde401c3e28085012a23c478b8f9f053a071c7af81c503f632942018fba838f14ac28c841b26ca4da47dd81c700860e5a9e8c02d04ea09f47cf808511e21a4480351a18a32149c0e1856d008a176c1b283e320434e9c0bc825b08f923c62fe81c90e9e07ec30e8fbb0b6623c2427cf7d005a012c8d0884f27521f643eb92f526ea20bc7ea90210cf61d0c13893d0a043160c2f285ef200e408425583e511e23eea427c3c507ba0f6c7ea9007109e3fe29e8c7d726ea012c0858109105e3f5403080e701ba12bc042807101de3e7a414c1fd0bd6109441451a19efa00b4025807306160c040cf81a7285a068c7cf8f5f104e173c78b91a12866023c9e887db287208540778b44a87317cc30f83b700d150ce0cf82f90a420c0428c81fd202e4de43a7875925ee16043be8ff90af250c61b48e74a34300b42128423202e3f542fe9379109e187c0fd87211ff20edc7dd8403234150be1e893f726ed50b67be81ab200d50ae0d28004a8531484a12c3012621508e1eb83df1f654bee03192faa83f13cc2c0541b9ec206c480554198eae1deaa0bc3c52649500600d801d0be65002a0ac5fd28d5070631585ff06020c1c2e481c123964e4c37e82a0a8231c0425853eb8bfe18ac290830127d6472aa07c62b28c5503616d91caa8171f9403f54099f7e50147d1808d278a409aa02cf611f46209c78d40a5a5ea1f140528380a8071ad434f41c182aa0704a00c5c9060e149c31591cb0b621d543a7869ea7eb1ad43bd4f0f811a512c78753f38eaa070430e536fa6de01fa9e5c2f9060e107c9e5804104d1)) (q (ReplayFast.packedGroup 6 0x11c0cf88f10a4e14842588059035a0c0432f879700d217242fc861d076e03140678fcd1fc23cd424587871b8e0b445e140cf8b92067c2fc805911e20edc0d680c527e601a40678ef91db63bdc3c386950ded033e01883b725c101a60cf88f1076e17e402c85c904e24eac43b8197001e083c3c98069012e033c7b18ef91fc200c497040cf8b9201642fc819f04e2065c1078877001e1e4c03480970a42149c9d588f1076e14ac28c881f019703140d68ee111f24bcc75d40c59dc63e449798ebe812f067c7b0902b035a207c7d14069833e148413893ab0bf2065c1078877001e1e4c02488f1076e01642e4804706021b643cb80691ffa3d847ec867d00620e62034c5f9033e09c443b805f00924eac30e87870a42149c2598721018a09e42fc80691f9a3e4424593f31caa198404b406984f217e417c8519092201a472a877b08524fcc77140c58a42149c2598f391db63cd424384291ca9025e28c82f90ef6179c0348fcd1fba3d4c24586950296171455388f480d3124472a8e6f08521ec47aa8eea80b317240cf83070a4e01640aa88f10bf239f41db8069103e1bc49f98eb31d0a1a7c029809704e24eac43b81971d320074a0081f70bda22d42d88ead10fe189c3c384290ff619b204bc19f0b9201a440f8eb300b217e49f98eb10d2a0c04290877d0de23a140238527096a23c41db8ea1012e018ca008e991d5a1e1c37b4069833e01644788e7d008e3a8429585210602146429380691d0a017c03d941d1d661e5c756809709620f9474a8e9d084a39e420b84030f0e38e204bce7d0bf24bfc74c8487283a3ab474c84290f0e3952034ce910b92067c02c85f90c3a39f40238ea105f214841838527018601a413882ad04f24eac43b81971d663a64259800f041e1d1c24487931d5a099c4274069818617240cf80590bf2187473e80471d4214842938069012e4eac0cb8e990966083c2448ead085236ea04bc19f01d63a240618e910b9201642fc861d008e3a8408582f9020e0c0428c830705421d1c38487031d62099c3bd8243012e02fc0218e9508b6032a04bc19f00b223c40238ea10a32149c23c83e527d63a6474e8ead091210846c540699d223a8406182f90602146418385271d0203f403482a10e8e3ac423e826908be09145ae406981863a84290852727563a64259848916e101660238ea10b92067c1808519060e149c74680971d0a01a474080591d223d7414e80fd034209d43c980a527a611ec22e8b6e80b33a1474080951d423a3402c814d0c12067c083852106020c1c29381090552207c25a82a71d6609f42458bf7019e283462687fd06d2369c18c833f06c221a441981b71cfa39e401d890680d3025c7428e8d008e3a842e4819f0a420c04183852701d63d7440f84b5054e3acc2f7827d091601a446994011d5a1e5c6e386631b7501a65058a0f033e172440f8eb3008e3a84086800f0056010c74a806901fe18746e193a104be0ba405682e2812f3a340cf8097018a3d74075c0410f2503160238ea10b92067c08585210a4e042440f882701d63acc74485ef01e609c40628e95113e01a401f800f01be121425885f70c3a03fe390875524063ac2062c271033e172440f8eb30bde209c7448ea10216041c02180c5017202dc75893a108ae08e42e286950d6223a447982cb0de608442438e9881e714842938109260e038403084b0812f3a340238ea10b92067c17c85210602146418385271d02025c0528f5d1d12207c062826d1d6211f422f82470efa1dec065cd950f36364a062c19f0b92207c75985ef1d42148418085270eaa4cec31191cb1d3212c41db8ead0f2e01742438e9d284e108472a88851ca219941d686e1030d02960228792812f3a040238ea10b92067c28c852708f63a5422e8069012e02947ae8793001e43e47488e8d02160c041838109053e3acc07382770bde121445d40a59d4217240cf85210602149c40f87551d6618748e585f71d5a1e5c74c84b1090e1e1c72f409780d2011c7508e8108ba00f41b58e8d029a17240cf8eb10b864fe4437887511da021c40f8eb30bde4e8434a88b70d561f0412387730c4e3bc47444087833e0be41838f5d04d207c420f4069808e3a840cf83b707761fb474c400d80fa011c0cf810b0212029445e815b0baa1e4c0f88041278a003c015804502ea08e4006806927a63a947508e811d6216e41e9917108ba1ce443a87f9262e23b404388b71d0a1a547598293263e039a034c0c500d2032c7bc8f13201e3edc02785c307aa4fdc04b40cb821604240d594231e023e147948f6928961ce443a931709ca121407780de818b3fd40d58f7480d301a4789900f1f6e170c06240698356508c7808f8500d23da2006c07d117a17540cf81f102ea08e405293c5008e1e4c022804108fe00ac007815b0a420c04293828f01e623243cb84b5069a032c0068eed1dd63b6477b8ee5284601a6034944a81973cf47988efb1e723d2c7a3872f0b72025c22e869528ad0036025800d1fea3ecc800942327ee3c3a006c00d0916404c7e28f230b72031604b8069a5f2021a006c0ff020e0424006814f02a226f44b48983154a0c8c08d8769254900360348f23001a3b5a034c04b08fe04240348f131e3e3c2475b94230bc21cbca25845b24060dac039887918ee03143e64069801a3b247698ec32846) (ReplayFast.packedGroup 6 0x3b9696f8555020e459474c862b0d2d3b8e2a887810c8a3a62770c0c303813b6e1aa92149db309942ec82689daf01840714ed3839e3ada3bbc53f0c7e1dda44fc2670baa227a41dc83b0621079e46081e69d9305f414f4ec389b24b3275fc70305413a567398e94882b152c20a4eb78cce213a759d08320de06bc8454eb18a4a145c23d4839901620e40f24e738f721e9c7394e5f8be6397a756c6e31d53112c149c56305253a864478dfe9d2b3a547074e9d81ae437274cc76b01f21a5c2b885fb14193a563d08e129d23168c2d486729d1b17fc33a4e89865a1b34326873e9d0b0c9c9694e8188a21bec35c88b49cfb15bc9614e7989ce12da738c3bd216539be116829c9cbf17d43cb4e39a07e410c0d7904c9b8f18749bc85f525cd370e3cd8ab89b771dd4851425384a60c426d3c22d0e060a7a6cacca725824b9a433c35710cd177e38180f880bf4b042ef819500be12da654c807189126f63d989bc990f2dcc1588b189307260c6e54c778186047a626c319062e2faa624c53d0225303636480b504d525a627c896890cf19c4337886697ef1c0c072877a97bf197c9dd4aa58d861042544c26b04d2175417e93dd0cad283e363816d04d5283696c80c094171ee461049bd8f7239c24cac2ff03e9264e1b0886325921f0c72c498399de05fc6b249698c321d92483c4f901f9240606182a091f3144481248f58ee207541884173865a05cc363826691e70f2c92f48f18192158c1b088d3a596047a463c7ab1c1d230641c880a917b230445e8cec91830af41588dc88333017c0cc48bd856632aa45dc595286d0c2e18282f7061620a245bc53b0eed22d6117869e8f971f2c046489f84ce09a402081769103190468c487f845e1ae49a94877942a0ac44d848758d8e1d72433c32d25aa4b7c11785b090c3152c1c387258e4a11e2427c7c3068e49ba2a9c553022d1f1638887c490770fe41fd81da90534b7c8fd83108fff0cf419d8d348ffb08bc188411d819204723fdc31125be07542d847f9a85648e23fad2cb06c1007e00f80e28fdf03e43e486968fb719c42d847c58e1a16c23c8c7b31b351dce0ea935e8e5f19bc9af472b8192158c08f47258a46105237bc0b508fd1bc62d8867d03260a7a355c30503e919f637e87070b6119b6430883a829f17c40a7466980aa20a21fec37707f9198619188668c4f013c9ed45d787924e1a27dc05709f50a361e1828c83d3175c0f440ff8b6e03fa2c4c4352739149e0d48588807700ec98c4105878a4bb204cc105013113961918306851f13c41474285865e0a1224bc1bf11e1060602e818083f717dc0fd445f87aa512a046c03d01190e8602183a0876b0dd41da441f80b622d20a8c5d702a1104e02288808823155499e43e780c6231a1ccc0450ffd0d363b58107066a1ca432586450a5a11442d8425986a24d6412c877c860f15049e042f18a8238c49e042eb8ad60d543be41e98726154c0f44293892e047a147c5110a361b2465442858d861cfa141c7010ebd09ce328878084bf15943be877f0672197c421812084231bfc9c041c186b224020dec33b039e0d84178827303fd06ee20884130a5906de2e893de82b70a14175828282a3010c8f3414f8f1619a496e411b8bfa19ca07fc5e10e461842079c38707e9033e33987010fe5032e13a80a8818b072440f40698b8e00fc034409780ba2302048c03f0b8e0582043c10b021a264c4ca802880d34ddc977816080b34c9c44e404787c61602006c07d033e14ac29083010a32149c023800d0b92016403480970122197c3cb80871eba031406587550c3a17dc25880f3034623e40678f6281e70c04290865f0f2e3e247b680cf890e1e1c39540cb808e016403480871eba0c0429080970122197c3cb82f90a321dec3c880c50a4214642bc8581286103167ba81a31eb5021e18080970122197c03485c9033e0c2c3c981f1008205d406280870196187416a8215044d032e2e482f90a32167c3bd8654818b17240f880a5018a167c9b98656818b17240f88175014a187436193730cb1025e03485c9033e17d440f861d1eba1d1c3c98041010d02462908301012218ac9f4409180d201642e48047033e3e043ed8ffd2056068c0d3879303e202947d19405005605d47df93c504720f5481394090d2a1c943e5406980b2067c295851911e201a406580970122018c1f287c51f4606b47b084170375025e0cf80cb00d217242fc861d00b21b6440f8747012e1e4c0f8800f27950246034819f01963f6402388f11ffa14ac28c85210a4e3bcc1db805901224fc406240cb8bf22324107801d00be07040cb40c5809640ac1cc9426812317242fc861d11e20edc29585210a32149c3c981f1008202940078175283a21dc1658ef31ffa3f648158f1b1f7e3e8c025845d0f1d01a60cf80690f2602940079373037501a62e4819f0bf21874478805900d2207c048806327561c2497f4091876e14ac29085190a4e032a034c65f033e23c41db8059008e14ac29083010a32149c3cb80691eb63b847b1804b012212c447c8ebb090e10a40398e550cca13ea048cf631dc20c04290865f0f2e17e4293806327564bfc00284b501b6109404840698a42067c2fc8059008e149c08481ad00d20dd403193ab25fe06f425a80db279e1a247ca406980b206b40cf88f1076e01a437880c480d3))) (q (q (ReplayFast.packedGroup 6 0x12b622d84ac99d702442e485cf0e9e1d1c3a68ceb17c73c8c90581ad17c5482e3ba920a9e471dd49344ceb812217242e7874f0e8e1d3466dcbe3241206b49324c9d80323c8a048c6150b92173430b80910832051c64e863f0f361ec46618cf108821c0467387f319b6337e1cf9298993b1ec46684be3a19e1dd486940918e8e172430b85cd0b9e18543a7874d17c6051c9c38cc719de02442628ceb0e021e946794091a70e335466387210882001495492ad24fe4974321824306fa0244645d3970b092f8e30b86150e8e17249c385cd0b9e1d3c3a693a117c63394392c54b0e49225644a857a97c74e1c6638cef271e111409f8be319be156c298857b119a201c79c8c9d04d6028c11181130646322a9d0c5c90b9a1d349cec547280e16029c7c4c5099233ac67287dd8a961f729c3c32b0e7d4e067429455023d3e367b480f90c8a3e329b9c35725cd4d960ae8004a6bf184c1f5534d8c8a4d7a9a4c64b0d961ca2815c08b10853ade0458eb6a04b0c7c0894e399c7240aa6d3c2cb1b4d25a616e89688e5f0ccc812411d868a04721a6c1d90e5d06f642081bc846b15541a6410b821608d299ed0ab079e433299dd2ad251a0f44869532b84ce4e441324c0d85b6303225cc15509714ca62728cfea64f11bc134532586b60c4298fc6050b614c6670184bf1c154c5e0d89307834648da937d23d215649bc86653038a46145423e52f9865e1ca2979cde10992381204fc09f01714bbe2aa8728a5db13b41f952db89f20fca969c3ef06e60e242d852cd87ae49fa91ed23d250e0efc94d526f877a42d291ec3cb07ae49d290fc5330a6237928e7c5d50cb5471e5c084bf1705303e29b85330a62303a178c32305e13eee197938d0e5132b613b8731195913366ec84cd1c1131463958a30982b14d429b853318291fee19687fa985736b43958e0a856b4a5495383cb21810ace15a8c5118620acc615470d86aa1c347dd50719022047a5dbcbb7098e132c5d94f598eda08b47ac4eb3a39e471c83881a503623aca8e3d1cf036606a47595071a0e206ac8e351cfa39e487c0d081ad1d65487e90f81a32139473e8ee91cf034e41ea903d207247a06940d89088a47b41e40d591cca40f481c86681a324792ede5df84bf176d37f69378e09099637f295fcd430e5634c2952c5a10b2a1b42628c2bd0562314215acc2d18c20ad4625526f898e12fc700401f8ab2124a00bc017003d48e62d685a30e35485679c920da8aa1caa357c6b70d5d3b8e1ac8ee29ed315347b4483980f2190c41c84e4860f01e43218306a4071cac6cb50f9821243e4093406f882201bc8b251fb8ba2195a209c413248a10627c2c5191f0a00328f3c54d26ba1dea40ac0a7102a3ce2359c6a70d6506460ae8d7a81af035c0c882a2a34317242e8875c941b041c2aa8a0ca2e3172431246d38bb21b4a89fc7b31a4d43e60508310a1071ecc63f4f299e5232ac64d82ab1969283e16c8a0e9dcb0d64083876d066a3b9214bc3590bbe4c5407140a1852e0282426c33b10993c2615b82bb1c1d38e671c81b31e1140ae895913f036238e2813c159004a006c06f82a6a04b193435f873e88eb11d4922873c9dc704243b692df1dc5371e1a8832b1b8e172c2e4873e8143028434e8236a03708ac140c3450501405e0d290c2a0271a84359500f88ea491439f500b8e12037a803c1930545400611586b29ffb0cac7d14837906e0a8a7fcc2ab1b793fd613e811e9fd734bc1558d349d931bec22884b08d37180434d47c7839e0c743e3483781e21d8a11ec8370f8e08f40f141ff9026205c3e3883f04523b240ff48818c7e22027f0c33327e91fd615587f49fbb1ecc65a4fd98f663592426c2ab10993f562ea86528d670c7c3598f389f9b1ee46b14fc58c8e19343e24e9986b21db408492df1d324bda7cdc7011f353f0e3d98c229f7f0aac1b04e998c8e3a627cac31f1e724ba479e4f919f2235ec7ca8d6e9f233efc7ca8f909f7f383c1578da89f7708cc14f42358ede08d41884fb7900e3ce2139c33304e53ece96d8f389def3bdc5594fa38a9a4f5a7cfc6a10e7d1ace05386b29f3713649f64f9585560acc6cc4f91857237227c6cf7d042139163d38e449efb15447be4f8985722f1279ac6c11e693e1631b92bc9f030cac3bd4f7d8c961afc39e4f798aa21e043bd86450c9648327bac5f70b613dc63dc8d249edb0bd41504f418d823d027b4c6c10e793d8e3dc8d989ec31e9c6ce4307a33223041834f5b8e56307a7a5c4f108f13d1e3e18d1a9e8313c43b244cf8f4e3092104c2330d6e1fc2103c209099d080e10382ed04053c260d6913090db3c242919362909b21344364f3d814e4afa362c6c50d6e1f6a426c84d06c13ce618f853d014e044a395c3450e553cd6278875e9e631bfc30f4ca3808a328a40ac809108e0922140c0c90ac60a0440a811e9e533ca46b782b71b513ca615682b11af51ace974824a8d5f1b142d845858d66161435747db8cde1f6a791c00f0171227e197889f0e513c7e44f873e990f321c5c247f782121db43fb86969e37083c9dd4f1783ae23ea789c5cf0b9609aa787c5a70b3e1c6a784c38726053be62e886549def28ec3cf8ab884ff205413f4ef384ca3b640bb4ef18baa1952776c44d09ae152c1c384788ffb1dbc3fe49bd865e4462463c9bd118e3842775c54b2651) (ReplayFast.packedGroup 6 0x4994926909b0d020efc93380cf24a900fe02f81330122185c2e685c90b9e18542cb85b30e9e1d1c2fa8721027a05cc0b1819107760b0c1be803f274e033c9d0437da4c21a04067907e858742f434080cf21bd00fe01f845b0486322c9b441918bea1d1c3a785b30b2e18542e785cd0c2e0244099805f0b9204f4390817302c61a3c854416387b60f241ea81910586058c3409249019e4942161d27b0d02033c9494191a3ca1a0406791ec82c71c84018824302c607e44128271054a49cc9d58191009e019a0c8c681019e48b20b9c17307920f5493c924f23d64a3c2558031236a07e41388275275648aa0b9d09f21b641f4857845b048600fc2c2939702c504f6390813d02e6427c857879b0f660eec65c90b90e0612ac65093ab20da09d4846417387aa428c8f5928f0f6600c484a82c310a2058a09ec13d07920f543cd87b30eea32e493d8701278504f63cd87b30eea32e4858870107761fcc85e405f8266185c2e685c90b9e18543a787470e9a04f40b991ef03220f5490590c523a21c240d0877524d2017c848419197c6336a0b9c7470e9e18542e785c90b9a185c09e874d1e4604cc85183d51b76482a09ec13d026602442e685c90b9e1d3c3a6817303220df441c419182e604f409980910c2e17342e485cf0c2a1d3c3a6837d032249721bec445088238449ce8dec832300140d681a121520f9c84383bb0e124eac8594173832204f409986170b9a17242e7874f0e8e1d3425687bd02e61c9441c844106fa1064721437da73a33ac71e821b06fa4bec3ee4839a4ba492c1ea909886fb1a3c1be925c82e70adc1588881273a33ac0b987a710721c0c3808db71b8a1104260925c82e7364c0b98dc09103366c0b98dca90730adc1588d9f02e6374a392c725107249341df909a9073484c9d04725a4aa49241ea9096895b1ef46938145166d064609e81330b9a17242e7874f0e8e1d340c888390c861c943de84ac907322042228441095a1c969ce8ceb1c7912b673187251c85064609985cd0b92173c3a3874d032231ac2568839241131ae8f588398d1e0012256c3d508b642020c8c74d0e8e1d3c2e485cd026606440d682b10b9e04f42cb85f5095a4e3c38192a9028a2dda256c4ad079a116c86444ada15e07843479108832306441be868f079a493a1bed26308b6492a0c8d26503c2441a09ec133012217342e485cf0e9e1d1c3a69165050a3da43978f7d0e7a152409e8191095a1ef41be82b718d50df65f98d8900f20df4321910a895b12b43de8d90895b0adc0ae91df0c861ef471d419183221ef468e419183221ef468c419183220adc3de8cfc83230df4220924a827b04f467c8d0b1a1e341c264837d251a493412191e8827b04f46bb8de51802057441c413d827a190c6b98de902ba1114002413d827a0df46b98de902ba1324904413da51247ac26481908267024430b85c90b9e185409e81331bbe32bc8b282850e5e3df45fd8d711a0a37540ae80790c8643f2099c13d0c2e172430a87470266331c39e85490f7a330a099c74d0e8e1d3c30a85cf0b92173430b813d095a0adc09987bd1ad637640ae8d830e5e1cf42a48d169ad71d1c30a85c9027a1ef409987a71ad63da439e85491c45360e3d38d6b9b621c0c71941338e9a1d1c3a786150b9e17242e68617027a12b43de82b702663da4397873d0a92388c68b8c6b82ba3762099c1330f4e38ca099ce2d04560adc36c87011c520a046358133172912b63d387bd1b0e1c0c6b58d83050a12b46634d839b0a3d5c6c144ad85621c0439082851c5a38a46d08e25172a376425680c9026631aa6ecd1e323aa116c8ed44ad9bb246b47d981a3006201ec91184ad242d46b68d3845b236537668d6807b243a068c84d4da1981a2e526c3ce33050a361a6b5cdb1050a35aa09ec0910c2e173c30a874f0e8e04f43d98d71195e1b643d8879b1bb6378438187011b423764156822b026e0a0462a413d84d6028c3d992531b421ec43cd8ddb1bc21c046ec93c527822fec09e8b7aa78b1ec409b8ddaa78331541a280c90ac64e02929c7030f3637820b9c22d02e547be8f791eb035a42ba84ad09504861dd48f550a3a4a642563ba924e9e473c8c9324fb3a12a116c8514ae59f660d82048c5cd0b921d1c0488ae4a74f427c34090a087cf42a484383bb07ce42ca9d1c1a1210d4e8684a83bb212d4e3e83c90cf03421a0484490d1041e19d2954c41924ba11142208e42a4bb001486081ad24b92b96111938702862cdc9c3813f15ca0c8c10f8419169e0c1c5d15261a0e60eec83a51ef8eea42c48f781ad24a5484e1ea83c9249206b48f250c5a18a47440d08dbaa3a31dd484050c58eea42c484883bb07ce42f20edc21f03b51456291851508f133ae2a28a5508f122060029261035a43123eec7dd20fa427c0d0908c8fbb1f740d681a723a11f768ef81a32441024604886170b9a17242e786150e9e1d1c3908ceb2426220467585cd0b9218543a3874d02861904111939d16522ccc26284c916621f74597526d8a9611e2934c7750d02428c84090df0342083c8484881a4d2051c3d88223110149a667580910c2e17342e485cf0c2a1d3c3a387212427482c93491eb24261ec41ea8033095949a60d68031249e49b41ea87b10959482e39090db215e41f484f87b1007e068484684ad077642e41f387092755)) (q (ReplayFast.packedGroup 6 0x16e43b7876d0c221c8412292e3029e3e821c1c8df054a0672170c4ad0bf63e940e28f9d0d0e3e5a13cc3d707963e3c7c986010959046e0008e931ece013c79781c51f3a067c17d830927ca20b433d82a511b6046c13c83b707be0f5c1e58f991f1e3e4c1d08399264e134a13cc0ff1f52098c2de8f06823707140008f9d033e3a4c0f88fa104f20f2c08d8f9284f31b64356811b8236053e33f8fa48197101c9bb4001838a067c065814f00023dec79f804f0bde516441682a504f23ee4019806d076e0df417082390706088499c817b20221654241848527850e0e00780411e2a0ebc25242e18e5a215a13cc1c51ef61dbc3b585db04420e6411c88570e421c9c39990111fee11bc36840018196000412282790cfe3dfa13cc2450e62053c0cf804f28b220b4152867f10ae08e413c819d1f7909e611083988003032c0a7830906060a740cf800084a308e442b40018e62178412280011efe3cac7c185b504f2184446d9375083e094213cc3cb04a3046c7b74001848a1cc42f0804f00e219ec46d80011e8a3d0c9ff83cb02363cda122c7710ed609e2000c04f00e220b415280010e62215c11c804f00e220b4152819d076e0f7c1e582c1048a046c7e084d3074211bc78e82512051046e3b8876d0235091636c851f0a4a12ec7d784d308ae11c4237824485833f3c7da8fff0bfa12b20a7c1c5033e3a9c7478e870bca1cc40a782bf1d5e17f474d871d09220b041e38ea2857f1dc43b5867f1d5609e60f88ef0829f067c9f2867b11b61dc43b7876d02a612b474b82431d360dd42d885d51d5619fc3398eae819707141848303053a067c3b7876d029e032c7538e8f1d0e3ad42f283830c0219ec256871f0e2e236c74b849f0e424dac75140cb86ea1dc4294876f061e147c28b876d02a6032c7bd8f2b1f160134300869b095a1c7c2ec8f6b093e3e1c0ce8f7705c21f62065c04f0196180480a8f4d070620b4152819d1f8e00041db83df09a64014238846f04f106761eb819c8197013c1ba87710ede1db40a984ad0b6216cc2ec82bf091a032c38f849f0de5032e7a6902f0e76032a379c5e5009e1dbc28f876d0a4a12d438b8721019618447998f491e760b8446e448d857e1dbc3b690151f72404438f803300da127c3ec8ff705c34bd422f42bf8ede1db415f90151f721c7c1ea849f1fed0afe3b7876d07be0f5c7e38fb504df127c38f414f838a0c24181829d033e1dbc3b6814f095a09bc38486f306fa1a8c38f83e7090a0afc1e583d71f5d0afe1608e9a84df0b843b7876d091a09bc7538e8f1d6a3a5c13a87170b721c84054426f891a09bc15f448d8ede1db479f8f4d1e6e3ccc1f3871f0e2e121439083a527f6090a137c27504de228c1c18fd284df1dbc3b6882b105a09bc15293e700da1214019871f1f8d0afe3b7876d1ef63dbc7c58f6b0e2e16e401987211185053e17081c506120c0c14e819f0eda17740a78f7b1d1e3cac7b78f8b07960afc3eb82a526ea237c1d2878b1a9e12147bb8f870e921c6215fc3cb0001053e0e2819f029e17ec80a8eb51e9a3f8c1e5934b0705053e17081c506120c0c14e819f0c0e053c13a8e871e7e3cdc7a283cb012e3b7a0a7c5dd038a067c28f85250e8620ac416826f054a220c0a78485096612347e98f371d36129478593e7076e0f5c15f8fae891b067c1d283b705820f2c79f837d094a134c2388f1485830edc0cf8ea71d0e0ef42528e971d060afe23884d2829f067c2ee87430cf6236c41588530b2a07143b8876b0eda1c6439082c1029e07dc10b8655057e1c947538eaf0cfe3aaa15fc5dd033e0afc75393ff1d550afe2ca85dd118a123415f42c19fa61a147ed414f833e17743a1882b10a607140a782c08e4b067c1e582bf06fa08e41cc448d847200ac0bd42c19e7e1a147a2414f8eda1c643b582c1076e2c3c0a787250e421db424686671ffe13e45bc42c18eda1c64390876b0e6e1d3c757900d07960b046d8879f1b651d3e3b687190e421dac3328dd30f660b0239bc76d0ed61c9669b879b1a711c2675a8fe3077e3f1a379ce8f1ede0efc7b546ad9ece3cbc7c9871d1f591a8e3518ea31f9e0efc7da46a38d463a5c1e48fae8d470eec1ea8e9a84f33c94128902e848b0f9c3518f2b1ede3c0c7c38279092209146b646a38e6209dc3518f491dfa3cdc2db82450d2a1cdc40046a38e620e0c415887b0d4612447ef82511e151a8e13b876b094a37146b686f30d463c821d0c5db07411a0625083948c2f1804257871e8b0b3dcc02e8fca895b1dc43b7815306e6176c2d843e78bc617947b743a78e82090a1becfd31f720efc75342c39122203c27242438b720ef49db41f98bca184202dc05b09220e9a0c8c2450f9506060458ed282e71db44334163865e152488c413d86a21df2099c32d25aa23d433b40cf933626741558996811f00c40474091915e126202fc5f1273100fe02f81330b9a17242e786150b2e1d3c3a385f50e9a00fc048813d215647a4944928d0d0200c49459369019e207493a867b0cee07dc1078181245104f63a685f50e9e165c30a85c90b9a04cc01f809100be185c2e785b30e8e1c8409e933b0d1e430400293e10eea090c1df9369252a207441184ab0cf623b48dc86ad0b1607e496e8271275648d209ed209219e4aec01883bf253a12ac8e081f904e209d49d5923e8123) (q (ReplayFast.packedGroup 6 0x127c38a409b8b720f5ca2f40718ede1dac12e87570da5019e97281f880030c0c184800104f201c40cd81c51ef60afc0b6829f00ce3f4c04d819f202a516441682a51d9600b40b484d30ec611bc3ae4169876e189a04dc37502da405413b87710a521dbc28b876d02a63ee404d816903e2085c2d89009083a3b2c2fe84071a6640343328db8813700cc030819f202a516441682a50e42013c3b7876b01363c542cc819100da4044008816b02de0f5436b8ff709e21364071409b8136098c3b084a101da3b5a0c8c59910ae404411c933880cf067c13c8071038a3dec0cd8001057e05b480a9459105a0a9402781911f7200cc0334191838a01c40cd800104f23dec15f816d073a1db425686070322085c33c4191a02a1c84128416d833e1dc4294830f0a3e145c0a9816d03223ee41b984ad0d360b020c8c16d06f600cc170823f0e923fdc31387d925ea091480485bf032109163b8876b03e2196c13183ff11ae3c5211fc37b05c208fc122900885c30edc255837c847f40442e181918066067c765840726ee21e43f093a91ddd05b6027819f0ede1db42ca85d902de176c0b68fb9006606447e9837d0be20b843a182710e3e1214251823f1fed06467dc90110e42013c0cf876f0eda12ac25783b70e3e09c417087430b16064478a809b07ea25a427680bc85c300cc9e442bf838a066c03882790002067c3b8876f0eda054c17084ad1f720dac15f83750b6216cc2ea85d902d2402480883a1095e1c521d0cf7b029a0c0c3b58309053e40542f7827728b21c9c34a83ad1b9e340c31e8592857f071403882e1095a3dec0cf8fd306fa0afc0fbc76f0eda1c5438b848504e207da170c19b00e207140cf82bf0c020b062fd8fd3201a3b2ca0b8fe880cf067c03342bf80e207147bd827906060c2414f901504ee1cb43b5876d1ba21e6c6e741f791b2017a0cdc071038a3a9a054c7710ede0dd47ba407184f2000416080a91d1e3a5c03880551cfd01c60fb8e9b0bca067c3b7876d0336236c33d80710e863ad41388616833707dc74d80610b7217940cf85271d4612841708eb503360edc15f88e31d5d0b863b7876d0c0212ac38a83b70e4218420fbc19f074e16e41de805d03363ad42f2876d11b619ec9ba81830e860e940fb8271090a4ff41d040a9858209e40cf8483015201441e582e100660e669ec824285c30f2c2f18f6b05c23f1c1cc83cb00a2178c3b688db0cf64dd40c18743074a07dc138848527fa3f0404b8ee685c351649c583ae8153120c16082790002067c0a982e11ed6013c05494590cf6236c1d783dd1f610ebe2f28399a7fe09147de40a99f5e1dbc3b68fc7073212bc30084ab0b661c7c1db827101510b8624182790002067c2dc83d705c211dc1d792f511ba18440fc83e726a23e2a1d7c19f000209e424182e108ee0f5c2dc945f08ae0ebc15288df0c2207e42c58f8708be064478143af833e09e424182e107ae12341d78f87011a3c0a246c5b907ae517c22b819f000209e424182e108ee0ebc22fc09b00821dc4294876f061e147c28b876d02a63dbc7c38f8b06ea117c257860109561a6c7bb871509f205b405e447787ae16e418183090db2178414f861111ba236c97a867b28b23dbc7c3806108be02347bb8f030942026c07680e285c30f5c2dc819f05c21784495861085c317641eb85b90ee214a43b7830f0a3e145c0a982e106ea16c434d85dd0c22237c152847685c30f5c2dc80330ede1dac7b78fe303f2237446f92f5054a517c1708457094a3f3a241c74104f111de7c583af809e06721ccc7710a520c3c28f85171f8e3ebc1ba869a858309e416083af073211dc24187450e76400a241c27905820ebc1cc8477033e120c24685b50b6e12ee122901c891b00b44614477891a11dc25d4483890616dc76a4483833e09e416083af0732123424183cb125607e2241c483005a3af2241c483118607c42db82631f0d12360cf848d1eee3c0c3a2802f048a120a246c3cb00a212b42ee819f0eda123439087450e623c44802802f00da1f5c33d937510020e94138937c891b0f2c02884ad0bba067c3b6848d118601b446285b50fae07dc9ba87df0cce19e4122901889770e7430483f309a5120e7bf85b511850e661cc86911ee50e661d782c1095a176c13c876f0ed60e642fd848308de12963a486d08907067c241448d805a00bc75c4483879612b42ee84831fde025c77444838796120c46d8d4f2052505c76a4483a6ea1f7c41784211de90e6616083af073a12b430482790c0e0e643488ff287331db43988679042e09461288398875f1a4474f43a19d5e025c73f42c18bb60dcc30482790ee214a4187851f0606145c184815305823a3c74d869b053e3ad43988277095a17f4757851f0bb6054c1b985170ee214a4187869b1d6a1db43c38dd10eba1d8c23783e309a50b0613c84ad06f609141c18f6f1fae013c2da867f1fb617ec7f1819b076e0f7c26982c108e211bc78585991fbd0e0e25685db06e61dc4294830f0a3e145c0a9869b0bfa0e0c816867f01090e0e25685fd06f60e0c80c8f830b6a013c0cd83b707be134c16083a108de3c742cc9028870719fc3438fec85c30f7c3134279838a3e74122868b1f41053e3318d5082371db47484001833e0c0c184829d038a00047498f671f3a013c2f2811b1f5a09e41708f8f0706) (ReplayFast.packedGroup 6 0x1b2004c76f0ed61b4436b87210ea61d1c3aa82391fca3fcc7cb845d001103ae05187710ede145c3b5852509023fc41bf846108b618fc672409b80e2017405182630002145c3b585250136176424080eb0d1a3fc42308ce50c7e3332075cfe9202210042308ccc813701c42df805d007a098c1b6819100021dc43b7876b0eda054c04d8fe9080233544d289a319ae4ddc31c85b110de1a0c2ee867b201a1f049c985fb1ef640543738800813701c434685e300e216fc131836d032200043b8876f0ed61db40a98ec70cfe101c0658fef19aa26944d18cd710de4bd431c85b111ba1f042fd82430db63fca038c2630ee21dac0388fd51fd901c602e80a304c60e740c880010ee21dbc0a980711d62026c2ec826f01d6117465f89ab03ed03ae3b8876b0ca63fea04dc05d014601c4758839d0322000404d860907d632fc22e84612005026e02e80a300e23ac4131839d032200040c68ed508c20fb465f407180ba098c038809b01d6063414683e720110a363b8876b1fa90636051800105f6145c2018117199a2f7423080a7203a0df48088c971622503417040eb84c601c404d805d000203ac2018ccd08c212ea075c05d04c601c404d8609073a06440008ed508c20fbc65f409b8ede1dac2ec86d10e421d4c075828d1d9e1dc43b5809a81d71dc43b5809b201101c602e80a304c6064400085170a4a120434880eb00e2063465d84ed19a50636000819101d601c422f84350319117e1cc8cc509d6330a1ccc4ed09d233b20c6ccdd09da32f2075c4d709aa32ec6618435197901c60c880010eda01c4075818d198213a4673843519b106363b686df199213a4678843519c103ae66b86df199d01c62ec87710ed601c404dc1f10cb501c63b69009031a021202ec2630322000428b852500ba123c038847901d6026c2018cbb09d2334421e8cca813703ac02e807104c600042478ed50732115c0c88e7b01363b2a1ccc001091e209c1f380010ed6100466a877505c103ae000805d091e3fc413180eb1fda3b1c3b584070eea335204dc09b0e6901c6000805d091e098c1ce81910ed601c47f88e9f00a200cc763845f1fd20fbc65f8cc70d4a0e6222fc001091e3fc402081910ee21dbc3b581530b9e117c7f6840708b60dfa22fc0010f25116e66a89a5199a16c4352861319a50dfe3b58775198d032e01c80ca81d70004075407180ba098c038840108060dfc1f3c5cf074f1dc43b586531d9d0dfe20184010002123c0c883a7075e32fc1bf8ec11daa3b2c73d873b00a20e621d7c39d07dd0e9e000829b0baa3b3a038c05d04c60e740c8800119763334038882707dd01c603882630eda000466b876b19aa064465d83a70d4a334c279879d19a10e9e02e800104c6064465d848f073a0b841f7437da052108466542e19f5200044d287710ede0c0c18481530b9e16c42fc85f5053e3e1c8178277194901c600082630ed633543b68cd7134a064465d839d0ee21dbc0a983eb0b9e16c4309879919a50176131839d0322000478683af19760df402e8ccd07da00043b58cd5032232ec3b680711e421a943548cd3192e13cc16a82e086fb3c341d782630322000428b852509023ac42ec83a706fa3c521d7c4031d710e9e3a9876d1976334c66b84d7199e063436f8f2486fb1dc43b5868d0ca63c6202ec2631e1a0e9c02e8f110ede1dac1be86d10e421d4c78a828d1d710df6786839d032200043b8876f05f61dac18481531e4209a41be8179002a16c474183ef1d72505c2f98f1c874f000417d85170ed60c2429285d50bb23b6478c8f21090210046668cd50d52325a02ecf07073a064400082fb0ed60c240a984bd1d6201742ec85cf1db23c841f5837c80bb12f41ce87710ede147c292805d09623c942438733135a330467481f7a6be16c202ec1f70912017477e85f100f63c0a0fbc4bd1d620e743b8876f0a3e14941d384b300f63c0c0fb805f1e2a220c46f852683ef1dc43b785f50b6207dc4d5874708b63c821d3c9ad198216c42fa83ea80bb1dbc3b6848509123bf403d8f0300ba0e9c9cd88e1110609c446f871f0a4e17d478a43a79e1a1dc43b684211e3a17ec339426f8bb209ba004c48700121e3a170d3bd05c10e86978857a86fb331c65f86a919290b8665c8cb50f3a32da160c7710eda0afe1078e8c853701049b642799f4206cc755426f80021dbc3b5848f1d621b4210bc6670cca38820c8c3b7042e15b40c8826f078a0efc7d8426f9d3e0ee474b4191876e085c2b681911d363ebc1e88fca842f0edc10b84d304c714a428b8416842f14a428b841704c6085c0c8820d04de3a6c7e583db1f9d09be1378e9f07823a8a137c3c507923f92131c21700020edc31182170322000428b852504c6328c47386a284c70bec28b83090a4a1b2423e875904d1085e10b819104a33a9c7e983c51fd1085e0c8819ba7063a7c1e58fca8323066c0c880a9076e085c7dc82458ada08fe00085290a2e029420d421783220f747d884ad0bfa070e3428fee833b02947f6419b83223a5c25685fd1d5e02a475386871d3d06460c883cf07ae3a7a0c8c0a903223a9a054c1530b9e02a20c8c3d11fd105be3b7876d0c0209ba026c04d033905b63b8876f06ea4c7a000c1b9000105ae251816a81374b9404d416b8ede1db4301829b0e3d00060e1800082d31dbc3b687510c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf241ef83d524ed05ae1dd83c7215905a61cf8a28829b05346e18ab2829b1e943d88ac8820b1e9452540eb8ade03aa04dc09b06ea0dcc08290ab216a0ee4860410586ea0dcc08283c507a249d2082c37506e649fc1df92948137026c1ba83730209046e1eb8e70820b03fc85383c1215103fe1e683bb2165026e1ea809a81d70dd41bc9410819718641f840c7911a1022054c43d08862992052c76d0ad64b6204dc37506e60f6c1e49272811b15ac83b406d87ba16e401993770dea01b2038c5950b3e195a036c04b07ba01aa033c05100c700c4063405d82a2045a026c60f0c1630c2022c04519da183c71540458c1a182c6614009a5ee45942a4814880030024033804500ba3e5c0268fe5001212b40c880011fd202a42fa85f900c50006022805d1f2e01347f28009095a06440008fef0bfa17fc2fd80639f9616143c78ff28003011400080090cfe067202ec04d0002002465185db0a2e149412e829b08fa018a026c04500ba01347f8405d801211bc031404d809a00240008ca305f60c24350826908e2018a026c04500120174026877106e61dbc2ed93930385019e22b8063847e0d9202ec009095a01342fc805c809b0134000800919460974031805d000200240528045095a1774651823903221dac3b68ff11ee6091411f8fed1fe616dc34a83e306ca1c8c74f8fcb08ae06ac358806d11d1018e00483e9048901760228fe8809b002402284ad0bea3fa400484ad0bf6000400480a5008a3fbc33f8fec808b000400480450d1e01340528fd6809b01740048245047e0f8c026836480bf043c0a4405d808a1a3c00485db0002054c0528fd71d563e84054816d07064022022c68f001212b4000839d048a08fc05283651d563b3c0228fa100ba4064a0b8279034e40242fc8f7e80bb3e847558303061217cc2ff85fb20124bb47bf829f010a06cc65640458d1e002400080a51d9e00b411f8365048a12b42ee804503220e5c026901d07d2402402e90190bfe17ec7bf808503561c8c1cc843d271101760008009014a1a3c0828ece809b00242ed80450002145c292902080130644000815300ba098c02f800901520134033860500c605b42d985d911924c1497f83f5093e1a347dc9011201a3bbc80a836b006610049bb86290bce109434a932314c2217a033c04d001202a402e826302a6019c7dc840100e20dd43b8876f0eda17f448485b080e33bbc7bd830d0606403410a81fd084a354a033c04d0d1a0172026c05d009a026c7de84031d9d0136131804d051a3ef2026c0090152098c026828d2011013602f8033001202a402e806707ea098c000876d26e221bc43c92f50cf61f8446e807119ae026c2dc80710012017c0c8804d1efe179402781f90e8609c4370816f01090136038800900be06440a9816d0bb2407407f808502d60132038c00900be0174131800103560a347bf806311921a1c80c4067801202a402f82630322000465d828d201206ac9828f7e8013002402e809b0d1e3f5a02fc00900be02a474d405f84c6017c1468eaa80bf01743468ea6809b01347a1405d84c601741468fec80bb00247e580a91fd203ac0388f9700123f2c0548fe902363fc402e8fb10b7206443b8876d0bfa017c33a820f1d8e3dcc03380ca80e300247e580a91fd200040388f7300c619fc4648fee80e300247e580a91fd2046c7f880711f6202342ca80eb0ee21db410d8674811b02a47f485e5029a16e41b58375032200043b885290ede0c3c28f851702a61a6c14d85b11fe63c342fe8695011a20347f7411b80123f2c0548fe906ea1dc43b781530bb216c42fe80ea80e300247e580a91fd2098c038868b1fd901c63b8876b239d0176391873b0e723fcc7cb81691fc90026131828d00e201747f48fed001203ae33f8fee801301c402e8fe900121dc43b682bf1ee606ac74f405f83663a7a02ec263051a173c038805d04c60e740c887710ede054c7f680eb1fde17a4314811b0b6217d42fc8ff31ee61614763814d0b7e0db43b68407019621bc9ba87c100be509c34a86dd0dca3f947f887531c91046e0388fed01d63fbc02e82630eda3b1c2038a770cc62992075c7710be61db433940718ee21db403893e300e201741318691051a40241608f7b0b7e0644777882f10fa3b2c97a80ca8137098c146407180e20174131828d203210042df81910ed63b4401c80cb10e61f9c77a842300e638dc320807e80e3098c02e80710d060a34343900880e310843b8876f02a6173c03885b114ca100420183a680e3173c21081910ee21dbc3b585f90ca61a0c7bf87df10fa4bd4767803908060e0470d93770c26115c2e186d12039017613187710ed601747dc85cf00e2194c7de407180ba3ee47d887710eda1a0c9f18fc080bb3ec4131828d0d1a3ef201ec05708462392004c00904c61dc43b5803d1faa3ef201ec0091f62098c0c8800100ba00f465d405d80ba0eba036d3750cf60db40a6880100be1ba437587c119e618ec66b405d8b9e00247d887710ede054c3418fc10be6046c2d8403d880a3b12004c26306da064400087710ede1dac3b6815300ba00f403885bf0136173c0048401197633544d289a319ae4ddc2d8886f0bba184c2f985f519a61a0c31c902d0db61f02004c09b0b9e01c42df805d007a098c0c8800102a603ac0048457070a21e43f08e9f00a2) (ReplayFast.packedGroup 6 0x5e405485a30b360054112861e802b16a42cd865701c602a4957837525320dcc94183bd0b36009c00e80150046087c11284b902ee1fe44d040e381c602a41cc814c81c718dc05481470196168c2cd818d0c364e1c3a987a501c505364dc8643149902a61ba837307de070c0a380cb048a02a40a642458b52166c32b85a3270e1d4c112861c847f0f0c1ee90a682f305e4532843f14a105e621a8439149901f6122823f1d2205e4167807d0a920de417c92f6859f0eec1af8e90848b08fc09385a90b36091432b41278b52166c093865680fb1db42b5857f0b52166c32a837706e64b6420e807d031b06344e3864314e502a605482ce877716a42d1821f0ced0ebe2af857a86f31524052435f81960c1e05480ea859f1ec43db8abc847f16a42d1821b0ced076e191830682f316a42d181790f0a19ca0bcc1c301c505be321866081c70674065809b14be02a407141278aa21952075c7bd0f6e2902071c19d0196026c3db8a5a815302a41ac93150152177c05483590ae203ac013801d01c6049a054c0a901d61ef449440df859e4c2a054c21f0eda0d440758027003a4c5406f816f027e168c98485a90cee4b9c9888511015216b411b85210b52008c1b3822303b60c42054c0eb0b36009c00a837306f20b541128223048a05dc054817904d602e48ec874d09da3acc1cc89a082f30dd41b987490e8e026c1f68eb3134105be2d485a30e064eec16682a3041e19da075c14301d505a644a8f3881d703ac3de823e81d704e4075814302d21ef451a416989f2050c0bc812f077612f42ac816906be13c43d8814301f603c4222857b11964b242d485a30e5605bc4b38a0906aa1c0c97383e10ced05be25e835f088a15ec466880702de0d54381828d05420bd41d78bf70ea60e621d7c9711e7227da1c2c3450703032475441798f7a287a0b4c139025e13e40b4843d088a29420b4c4f1075e12f407583810af623344038169151a25ac79c89ed028628d43da8263154505a625e84f1075e0e042bd88cb259216a42d183bb0e5605a433b93bb070905a625e84f1075e0e042bd88cb259222ac466880707761cac27c85a30b360dd4013801507ae1c0c16883e112ca25744b3839f089605a424a8955017e030c985861f12a605e430783e323150f861688703097a15ec4678887119a201c46588ab259213e427883e114a629f41cf83e7051a050c06192c7145d0f9e4f4902507ce03c498543e793d2294c2d1859b06ea005430f81791356183c1f1d257048247d21f0c2d10e0613e425e85a30b360dd400a844b1e7205a44f389df073e1254061930b0c3e26640bc860f23ea495c0d683e082d30b4427c84bd051a050c06192c7092a05a450f43d789e2255c5048f3913b2050c4ff87b504c6286a1ddc1430f7a25ea1d7c5370a62259a1ccc37506e60e649c283bd074f0f2c854439986ea0dcc939811b252d03ae27380ea872f0d6498a438593961f0c50343838fa2233c2bd437f86fe1f0a1c0c55b0abe26021bfc8110af50df63e183f7011610d4421435f8a6e14cc4b0430f8d9213c437b42fb867a0d82170d17b22f2108c88d42c19e7223bc2334167839e022c42740cb819625bc1608335027e28ec3dc8aad154a3e8c0b342c1819625bc55987b30581097621b840c82cf04e419a8555004e0054087c0bd022d032e17d8a3b0f662acc0878027002a1ee4556816701960b8416d888f0171059e17d8a3b0f722ab43d38ab90f662acc087816705c21b0c197825d17ee2852170c027002a0dcc1bc80bf016e1b042a68f4a84bb0bec51d87b315660b8419d87b9155a0c6412e89bd0a5e38c408942e184e21ee455685a90b360aac43b89f3050a26f42a882210cad059e17d8a3b0f722ab43d38ab90f662acc170830f142a21dc15589f30d860cbc14289bd04d614442a8816715110c3e17d8a3b0f662acc3d38ab90f722ab4170835f128216a42d185df0e064d040728edb13163cd44de85570cee2a444f98f39056e20144d892c918ee4c2a170c2fb128228ec12e837522f204bc4c5833f05c2285438186ef01ca3b6c8bf8f35153a26f42ab8a91092227cc184c11f28aa3ce2170c98b04ba009c00e827105c245a407380f101d50b861ba80c301922a743808e7881970bec087830905ba032c3a8830f05c22ae2187c2fb0f4e28ea065c37506e6026c0658a588613166c2d1837506e60c243ac83ed0c3d0c2612e837506e60c3c8c2918b06fa0c2452c83bf20bd0df61ba837301360fc452c430f93620dd41b9860f14b20fc4184c4f912810c0e1a8931485f7050c4a0425d84ba2502170c0f902910b0609f8a3a84f30cd408b42638aa226f212ec14304c6028c1ba837301e203ec09c812f12de262c13c84e709f213c454e8a591522029c4f9825d0582285406491a720ce0efc8d442c1845a0a3477b82bf8d860a6e197826884bb28ec12e87b315650a3611683551d7d0976361832f04d609a41168a1510ee1cac0b388131386201c272825d137909e60a18a3b0f722ab2137c22b055e1b8c14042638136070c52c425d8aa229b2122c37706e6105a121c3551b4d08fe04d81c3143d06761ba837307da06720fbc1f70852108489b41f7a476108c89d41c386ea0dcc1f6419d8136051449741918a9223fa0c6c63f0c8226ea02dc5ed00b504163de810482df1ef44ff416da47a)) (q (ReplayFast.packedGroup 6 0xa662a88728852b329c960877e812b0a6414a831080a7025402987be83df07bc03f46118dfa08cc15045a3866a4bba2ccc5cb0b921cf228fc2db057d0f3e1a2851e82370f3c08d40cf8b46033a26ac32f0c2112360ac848c85f315342cc418589aa061205cc2f90171008e1a58022851b0b2c146403d878600f233ec55126910c2e17f830a8ce719243b9465d80023a2a11ec31d047906f643581bc8cb71dac506437586a60dd232ac3151099194e1938f3c8c7b0d643fb430d86663a62185c30d061518ee2b7934f03b2119a31cc56f08ce1df2314c56f0c4f0cac1a884d88b7308cc34f44d989b24d622c2c15902aa16e2118c23101a24eba27bc58509ed185e01b936f02c118460ac8153252100ce2e380328c0f291c3d08a3c8c070cfc3fa872a8aff1b642bf460185560bc22f8c7bd0f4a291a176c2ed05e1179e1b18f8525bd168e2d189db0562275a2f1c2e51d6517863dc89b28bb30d4c15340b782c602da1a7c1090ed60d3a2e7c7a70f722afa2e1d13b034644ca2dfc9cd12ee289451b808b0cce10f48ac45bd8632150408945938b2626a22dcd02705a20a7a2dac7b30b6916de22582c082db0b1c0b645b5828a251a2d8c35d2409147e064851e84f3155413c434f869e0cac96f4593932e029c4a845858f661e9c56240bd8b5616943be80bd0efd13de521879b148d0c063758280817b0d5c33b40b7828a05040a380bd028a051c05b89370a8a13ac47f8301124912262a283b389d6160205ec0b7123a251c48889250d52149c3cf892108ae252a05bc5a50b3a004c00d8025016e13dc27584df09e602f4a2783b3091224b448e81411222029c2c28593230e0f448c04593877e0f148c14585a0b2415c1dc905a891302dc27584f7126d02de0a08593002600940a280b70b6216d42448585126d12262db85490036029c2d281471e722494402833f2592242c2c081910aae15a44a5811f024224ec97f89330912122c8c384250f1116de05385490b4a006c0a38f39124a201419f92c90b0246342ab8569024224cc97f8423231116d60a289108b0b15242c245b1828a16c22c2c6c10b0916c609b89148b5b16ac2ce8fa31ed20ccc32b45a9971e24348f945a3855a0adc4fd459b98a227ea2ccc6c11d85164e0a2891c8b0b295423e430192961e7c4a340dd8ade3e6a05cc013004a041c05c80b70b0a164c48e80250036042418080dd020e05540a985991eca3d447968f0504fa091c7d58fa7122a244406480a7127624dc38086c11296251c3cf8225124916660aa81530b32090479382751e9d166678082751df5164e18089208b0b24640aa81531eb90c06180810902aa006c01281590b0902e6009802502b2054c13382650d9202e22c5c1070ed60cd496f4585853a402c14f457f8556406a2b6c3792681149e15590008a4b10dc44b4189862a0adc1b0416d83124cca0b5c43d08862e6207fc16d24de03fc0b590a687d7091420f85f307d5147e2618eac8a2f08b4164826889f71d9c29d885488630e7c21844ad895a20120ecc1d92699138637f867126e5065e0cb8eb289b303043be42938db20a4a233c70f0e1609121d5c4bf089615ec1d5846689af15bc3bf44bb8aaa4594208845b23f512e6197877a895b4b243e144ab8ad615243be80c12621129681587c2858314f405382c0838f00c40d1804f038e1d0a250c54519d6160428d865d08f9123e247879b0f4e32da247ccf30f6632e2246c5f50d3a0912241c56b0cf112065018a7914fe25f44b1921513c511de3bd85110a321df496f8210806700cc1e8804f2689118623087bd0f6232da230cfdd19dd117e197845d8d863c7a22dc3331fc21cbc97b8647048903062fd92f70c56030222bc70305d510fe2f988ea883f18ac2fe8244881b1c0c9a141858ad20612203c55f20e215ea202c41f09225082201c71b1eb21c5200ac0151f19100600a87fa87e300547dd43e7802a479a1f1c0150d5d0f8600a8fc487af00547bc43bd802a1f6a1ddc0150d8905ce00a817287330054414430b802a0c2a1bcc0150f89084600a821086ef00549ef41b7802a06da1bac0150de108d600a823486e7005433e4259802a0962056c01501590d7e00a938c860f005448142cf802a4e92128c01526b9030600a80c0848b00542d84029802a00a210bc56f0e021dfa0f2d1fd054206520e1c05107923d52047c04f011d06763e388648337066c128418d831a199c3318d60831b39543328d56829f085c0a78d4c82ef188c2fa803f0c3d053603984fa820b05740f240eba12e42741e1909881c72c3458d82b91611032e58a8b19097e2c5a052d1c71709026e00a870d0fb5005600a8105019501f616492d6802b01f43dc801480fb026c00a807d0f4e2b0a04dc0a509ee067203ec19d014a138403e80e2802b029400a807d01d6287c04d8105019613dc27080e3002a05dc5254105802a053408240eb8386029400a84f909ea03aa0bcc8a51115038e2b580e281d703ac06541778f0a029400a81770196067427b87a1148105de00a8104829b005418340a580fa05340bb819d0afe15f4a1280a482ef053400a835e829b05343d3894e829b005449441278ad61dfa071d3110efe0d5491c40a986aa4c4200ac2230029009e2b8935880470b14999401d86a24b9a00ac01506ee0dcc20b8127083100560a380cb0152) (ReplayFast.packedGroup 6 0xbac49f92e70cbe24d41c182eb087a24fa1c1c36d06de0e0c215459b85d624fc2c9c7b50b1704fc49343eb8a9a0faa2c2c57107dd15b63db8ac089b31edc51f439b887a289a0a8c279008605441cd85d30b450b2e165829a82b705fc0ad42eb828e0baa0bcc36b06e20dbc0bc42eb85d613620bcc539081605e4232453b868e0482280c3f9018913ee74285431c4d0bae3dc82ea897702b4014838f08f50bae17584ba89ef1b3c28042eb828a0bac498854709ee12f447f87a7129913de17589310a8e0dc41b68137122e1e9c4a6845711fe248c26f893d09eb158c24044d5a6ae125225dc14512890bae0a084bb07fe0baa25dc13709750bae3d987a70f720bac538895f14ea29bc2a4816308ae278450082ab045602f4534931505e63e8c3bd901314cd0bae3d384d50f720cfc175856b09ea297455d844108ae2864543836d06de159409089d506ae4b0c98a865f154210ac989872a89eb1ee427a814509ee13ec48f8163065e13744e944fb8f72251448d845706ae248c98a80cd055608ac49e86d9050113de19f89350243022c09044f585d6110421b8a4e89bb0d5c1b342eb826e0bac25dc145122d10ce35382c0885b04c44a642eb88660bac0c884ba82430db41b78565085a048225dc4bb09ab05144a644bb828a051c3d389268973040c1b8836f0a1e206c08f4433828a135426e84331272151417588ff09721352219c33f02060dc41b784bb09f6204c08f87af128a10cc3cf894c8867115c2198923019224f226ec14709b3051449344d5828a252225dc565126912e64a68147097110ce175931506ae246c219893489731e7c49344ab86e20db4240c0c9092a22cc40d872a85d7040c25e84f309ba13a427a893d128a24e42b183cf12460bac4a4853b09550bae2b1810306e20db41758493115a120429e8913066a12e43d0894c85d71b6436f82eb129912e61aa836689570dac1b8836f0ece1a943e7885c89030dbc1b884fb129215241d1836b08c61a8435384b9123d10ce1b78103090215941b8876710aa14fc29784fb01160db42c0851d0ad61f0c40b87d1086619ac53a9363152d120640987c2889f0ca49ca427d865e1b0c5fb41c784fa071a14dc22d053510562a586c10a2a11e420a844f08cf191406243ef86a20cac2a883ee88bf122c24391a888b7328c36484d2883f107c84d81a323b5107e0d081a720f10ff68e681ad24390fc62e8862d0189004e009867e87df004c26c43eb8026189a1f3c0130c510f8e009863887c3004c31d43d7802615b21dec013083d0eee009846686f3004c1f540c1802603021bac01308b50dce00984ba86cf004c255409b8026026a00ac01300290d7e00983f0869f004c969430780260f9a170c0130cb50b7600983e2852f004c1f0428980260f5a12cc0130779094600983ba848b004c1bc42118026084211ac01306e90566009823482af004c1b9415580260962056c0130159054e009835e81ff004c18340fd802622fa067c01304a1031600982448053004c01440b98cd6059a05bc5bb0d45021e1e280312659009684781b12485008690780212482068c86a402183620694846401ba89e1062009c021016e009430380130036087c112822301721dac1a7832b06ce179c4d3899112e6060404340b980420312012c021004a02e4062c1470d2902e601080250ed6050c1b480b906cd02de1ae85cf004b17c405b84f6804316ac2d281590b6a1a740108677043a086c1ab858b019e03fc07e80b7262a009409780c505b6117a012c01b004a0a5c0a440fd81fa178207fc76d0b4a16740aa815702a603fc356861d05121782067c5ab0b4a008433b8357043a16d434e876d0b3a05540ab8153133a033c07f86b10c3a0a260a282eb1d663b34144832f05cd03fe37787030bbe1612067c5b50b561694010867706ae162c34e8959043626d410e899d0036009407e9315019e04bc14b40fd8d6205142f140cf92ee27ec51285a5003600940a992ff1462039c2cd80c91026201c2728a210aa2033c0ae89db111e26f451583cf1479033e002919d0846447a010c5b50d3a05540ab8697004214442b5856f0d624eec4de80c50b7e0d5c10a40c58f7a261c5088a9913de02f618a860280431a5c2da869d0b5616740aa8153017a4c4417983550042088406281cb019e1ac43a3873f0ef6154432b40cf8b4a16742d780b703221c6c26e861a818b16d434e80c5016e051449287b91285031635882dd0e9610440a44021a6220bcc96180bd0d2e16d434e85a50b3a004c0ab801b02a6089c0fa82730c6e1a6c35885bf004216b410b80c50ea20e6c97f83ef01fe1ef452b40218036004c012802107fa4c441aa80bd28521a5c3b685a502aa16bc0a986b10b5a085c26a845525fe039c067852d0aaa052405f848101fa0b843a68eb30b251a763b685ab0b4a1a722dac76d0b5616942da869d843e19dc9ac852106cd16d634e81450b6a24921b3c36306ce4b7a2f8c5f10d5e28da358c6ad146e1edc51e46af8f4e2ad2356c7bd0f722aa234ac695156a1e6c557469b828a02dc35685cf0d361782356c99d0c0e1a6e006869b0bc51a7634e8a370f662aba351c0730c2d178e0cf85a50b3a05540a9861d0bc50a5e14b81c08d3b1ec43de8a428d371db41aa92de8d2b1ec43d28ac48d0b0cb47ac45e78ed6179a33fc32b07ad))) (q (q (ReplayFast.packedGroup 6 0x95454d82af1312158c1788a8f0016485425589f1097a1b0c3af82db127d1266175825515360abc4c4856306e20db436c8703015e284a157c2eb055d102e038946a85e30bac0488ab108162aac7fe8a391f460ccc4e082f30d820bd49a9854d137a27c47b482551536002c24c8989067e02f4509870327762a0c0c089d1081e096453591a105520bc224cc2eb01222ac42058aab1ffa28e47d18333138215344de89f1001600542ef8a6b14260cec300448191ee0a9c1198258881f15343bd873d05ea192c322824507ae1fc412c440b85d61ee409dc13b147103ce27780f287470564454880f1e710de622888b4855f04bc49f425584aa15bc175877d05e60d5c4e882af05d603e44c4809115621dec2a88a6b05d62a0c21b853a855f0bac1578a8f001609542b7877d06a228e43778a1301222ac4350852713e21b0c29c42af85d609542b7877d06a228e4179809115623e8c29c425585d61c4c509870115561c3c0488ab100160dac1b783a3151e14f41bc825507760abc4f8832f1d12054c06089c10e7e1544191863714d601e4207920111210abe005853d063e08ac35382af014e1f540ac425580160bac547853d14262aac12a89f104560abc359425585d619bc4e88a830c6618ac3c6809115621db4005836b06de0cbc060873f0f0214645358311086e07d44e0832300f2190c205866d233107d612a81f486f30bac2b7935906f10e8e1758091156215bc1f5837994721c0429c409185d62a0c1bc83590ae20cc451c87af0efa2aac36c870101222a6a1bcc2eb13122a0c175833114720cfc00585430ece04041b8836f0aca216442a84b910c6204c3e189d106f2037c555437985d60cc41d140df86ae030c19f82eb262a2a6c0648a130e060a3406f89f1031226ba102c667068e0812048c5611dc20242198c2eb0275024600585430ece04041b8836d06de02420acc00b06d60dc405384688277050c49f41178662045a005c00b05d625b409c893e8017002c2ce40af81921cac9ab849880bb16ac49c400b801604e42c5400b80ba002c2c9813b0a9e02bc0ac8379027224e21bcc4bf09010b5e54084bf14f507a619a8217051218ac1b94159a2ca15541f384110ba213640a8862b042d05461dd83e309ae0d5c063c5fd0ced02be19a84bd015e168c20882d702a205640f440af815e0b5c063827885af0dac1b6857924e502be2b784bd015e054416b8ec90822459410b86bf0c560de216bc1390b5d02be19a84bd015e0566144861307e502be2b784bd0b5e056425984b70a4602ba0acc0e904f102be3b581070ade155429684510e1e12a40ac83ed07e60e2489786d5015e0b5a2a7cac7152a132c25f85bf157504ee2c9813b26f6153a2dfc7bd075d16d61c38515082d153e09c89488277002c2c9854f0276002c2c987a30a9d04ee4a2813b0f5228fa2a7c139129225344a284c70a9e24f22d7c939099625122d6c94d12720c0c2d5c4bf1279164e09c85928b4b0d6498a8a808b47168c54f84cb1515168e26384bf1525120609c893c88cb28cc25f8a2c8017169409f800a875b0dac1b8853108c9031e02193912046168a005c3ad0016031c3d48926875b04e42d240c780161694175813f0f4e28e2005c5a509020bac00583ad018e2ac454d8ab705d615541f38a390a731ee455540c78b4a002c1d68539018e2aec560855507ce1ef451f459184b2274c542843d0a75153e2a78590818f1eec2d280c70f76169400583ad0b5604fc52245ab8a72002c2d285550b230f9c26c458d8cbe166c51345398902002c54f85390f7628ca29cc13f0b490eb61d687b50f5a04fc51f43ad85d62aac09f83a38f5e28e2005c5a509020bac00583a3075a0ebc3d88a9b060628e21d7caa1060629121d6c7b305d61ef455843a389020bac55b85a500162b1c09f87b51491002e005805d80ba031e09f8a4880bb0bac3de8ab680170bac02e800b0f7a2a6a005c4110d6a45942e883351f4615544de876b020e002c2b78701042e05440f483bd0376138c13c84b708a603a4998405d866a3e8c02e82eb0b22031c29885391536163451c40c7866a3e8c2c884110d420bac1b5837108c6228444980c7042e0c0c1d6865f1472156c2cd40c788221a841b8836b066a3e8c2c884630746233477282eb15360ebc063459194ce2a2c516858d8ade0fba1d7c43d075a04fc51943ad8606289a063c3af1309017619a855505d60dac1b8836f07fe45942088fa30c6e1a8402e8539075a002c54d80c715150eb61ff853905d60dac1b8836f156e2a5c063c4630886031c453400b8d6a1744390859106d6002c2c6836d0e024c5410b8357077a06dca07927d24ea489c93b86ed283223f492483ad04ee06a43a145a585d625b42cec59d0f7a256a2cec1431225166e1b6836f087a10aa240c59b0b3a256c0a184808b3b0bac2cd87bd12d914e6175859d151e14e4535459d8a6214cc533459b8272120226cc7bd09b1120648982eb127e120429889390a6a252419a82eb0b3624fa240c2eb127e15641b8836d06de120436c801f115a16744a4876710aa040c48b87b50256249a2cec33505d624fc1b6837109021b6400f88ad07460dac20886a108c624e42cdcfa30f6e2512240c59b12920bac49f8481129a162e3d4858a89030bac49f855906e20db477289170b3a0d5424089228b3b) (ReplayFast.packedGroup 6 0x101a2c5c6790f924c3a2c2c7b11795043e25b84b1279a1134087457987e60fb42e693788aeb4b040ca94130eb9153e1fe8579083f001420f90990346486a20fc1ad27450ff62a7841f07f915b6002856d035e068491b456da4be069490d454f883e42222a1c7a5186514ee09d87628a73144c2298849096114963d88b02895b12b479c45238a6e13240b443d387be0f4c854425f87ee022c12f450f8f7a143a27dc7bd09f5143e3db87b11c2913ee3d287b11c3113663d287b71c2d05c6196817089af0b5c14244c3889a12c403093ec86bf15441af44058bda101225cc25907c112d62b78eda8957316c6208f3917a112a629b85311801126625a84b101b2129a05fce051b023ce46054043808602fa077c0ef0ec5124e3e4931088a7144c96842cf8c9e19240624253859e00a2000c00104a50e9e9c2811b074e49ca087c51308a6043a234c6130c2a0312232d39f0ce5118e1c6926c859f0b3c47d445581b2115222ccbad09962e9a22ac0d3005110ce3d29300885b1edc69044098f6e3942201c1930bb10ebe7b48f350c8a055a1d1c3331f450e860728c5c8737076c68643838e5e08421b8c21126e50dbe3978697060e03e21b5c33508223df414486b506d50db639783751fc20dae12c86ff26e50c1e37c825885e314dc2998c1085af193432380c485a71ef43d28e0c8587199c29242af82fe080a14bc7f50f850956350846880a71dbc99b4027804e513a005c00b00a505e600587cc82b3002c3df41338f862ea2098c547024313cc47f40e5812237ca06fc7fd080502be2b28e4e81231594333808b0f864c4c29240278022115200fc5fb0ed651ac3e48133050a08b4787400b824205641a882f1004e0e6c06f801f0122002c4c6855f0b2216842d3817907c62a4c2d18a9f055e12ac7c08a17048a0392005c15905e2009c32f839b003e002c04885370ae216141f58a6f015e110c12a8a84815f056400f8091026216ba013c0df02b2007c048829702420d44013801d07c60f5c36c87b7131a2a7c0578a16852f0e6c0ac801f0122002c0909359003a14442b78f0f257a0a5c32287b714de2a140b789c48243048400f856d012105e6195830681bf02443db809102f215e42cb859502b2007c005853706d60dbc06f832b060e2a4c15793870c6e193432589c5058629ba157c00b012214dc3508153074627d206fc09102f215e42ba84bd0b2e16540ac801f001614dc080837106da0dbc55d82d70ece1e7406f885b1582028c3e8842b0cbe4d6400e851b0a2215bc2d1847b01fa11f212ac55b070505e62cb859502b2007c1cd832b060e0bc45498179270e054c12a89f482f3165c1cd859502b20cac183801f05e22a4c157800b0c9a175432585d1138a29bc03c81790146029c4a289f505a609aa1cdc39b01210abe04882af07371edc00f80910f622aea157c159003e024419582f108860abc53742f18f6e024216bca87003e02443d68a84855f154432592f682b3007c26c809080bb1534067873c803f0564048801f0f3a25240a1805c803f007c02e81431299056602e801f0016024429b832b1ffa0b5c4048807101e229446682f1152e0abc53a8551137a1dec4fc86a102b10abe7fe809108860abc0a185ac85e3002c048853702020dc41b787690aba143a16bc05d1ffa0b5c0a1893885af017400f800b012214dc1b5836f1e7204844fc828505aa26f436186370aa229d427289c90e5e191c22184091112233415784bd097e1d7c09d8aa6855f002c04885370af6157c216898e82431e94048405d803e0bc404887a51491007e178801f06064c5422c833906ae0e6c4e78121144d007e04887b105e2002c2318351003e0ebc7fe8a8b00ba0abc4de828505aa1b0c43f85110aa205542ea8a690e5e09ac22189bf014601e40bc405d85e202443d88463003e01741d7401f85e202443d88463003e0b5c02ecffd0286017216bc1431291007e2318091003e110c21e8a871ffa298c53d855104aa26f44f2401f88c60e84219800b012214dc1b8836d003e15ec36c88cb003a04f444988ab0cbe146c288859b092a0b5c54380c3140a0cc495e8f81059a06de0db82a288c70e84219800b012214dc5198979148a0e6c23184ab0af627f446593bb11261632231ca33012213142328927143a1b044478fa31ed225a44ee8333133e49149b289b6874310cc00580910a6e0dac1b780f90db204d45198a450736007c232854d1ed200541868637144626dc161c2c308110e6e1cd8090803f002c048853706e20db41d0801e886710cc048445986060e5c4bc44338ab2157c2ad85a512f20c0c4c242d78122289c540897f150e12ac7fe82d6815f02442ac837106da02ba1d6c4bd0ec50cc6119940285e31ef404842eb8e0a1d7a157ca8b13d60956048800b1e72029c40488a5075904ee38286fb018902461758331147202443d38ab681bf002c080837106de13ea048c2eb0276002c17582f1151e14f412a8a9b01222ac41b5837106320abc4c4833f01be2aac26183cf127e284c1aa843313e20cbc11682c908b22014450811308c6028c350851688b3158c1b8836d259222ac08f8459092510ce00583710865037e17582af13120cfc12a8a9b0ac60bc454780911562002c24c8a1304fa27c45418f39100a201c9648865023e1f0c06f89d08933126417580911562)) (q (ReplayFast.packedGroup 6 0x115c0f393b105d9062618b87a702c60cfc220836108e6115c98e81891026201c2728ad305562b520c4c317067e0d8435981890556087458544738c861e9c573854109ca01e4405888d04ba2ec2220c72110c62194964880709ca2b9c22b86b0852f15142a484dd066a1ee459a866d15c62eb432181f99016150403c83f7086e11ca07fc21b064e18140b1901f0d8207e43508b9b16fa2d0c5ac863f15b211040968af702c62d6418a833d01fe2dac14b8b988c7f149c5b58457088118160fc8b7d0a931ee45d044418f4e2e921ead281254e0f54861436595e60c363d38b0483f30c9c18683650cb101662dd81f9006e01621c9c7a717750d962a48fe106663e8c97b86470ef6174410d844107260d942348679044218fc2f186ad0b2210dc5bf87a71761164600290c703624ac2220c21b0a920dd419992f70ef607c4110844109e60fb2220c6a508820014356860f0c0a16443a986c48c0b0e9c8618605260d1b16220863f0bc6431c95583d525091abe56b8b81014e2d52356cb1f0f4e2c32352cb7b0f4e2e5a32cc30d0a8918fe59f87a716a10fb61fa85f707d9178e3338665176115162a28b870f422e2a2a2c7a70a7f1ee45e6430d864e050419985490ef61a8418684dd01fe178c0b18fa30a7e151431f809115e62b2c57d852715e118fe5bf8adb16da149c5d345e38a920c3419984dd0bc2178c58080911759178e3dc85e28bc32cfc3dc8b4c8a8b2bbc0488b5a8a7f2cfc5688b3d1676149c5a343278a8a2f1c5cf853f0c7e0c9c1118b330bc218a603c84e51016223412e8baa8bc304fc5704545828e0c9a23cc1db15c50c9e35293550c521ecc35687b30f562e1c5be85e102822b5c193810308ae2da431f853f0ece4c745bf8b8307ee10dc2b2872b1026222448288551cda1ddc224844b06f61a845c0854509d611e2314d3550d5e2e2435293550f722f2c5d186c50cb218a422b8baf02322ddc0488437169e4c745e080e1019246f2362cba304362d3c0488bae8d672d4c3958b5e8d632b54571872b263a2b7a2f0c5e1167d1abe09b8b028d5b04dc57946a58d362e2c34ec7b3179d1a6e3cd87a7171118ce43182fa89671ef45fe42c58f7a379a103c7bd0965008e16287032776081c31980228cff4b2c17dc31705f519d63d88c088cc31ec4705462da776090c316828c8caf34142728bfa8c0f181c5ff437f886a0dfa2dac6611be516961638e6e80471f2433b85ff004515de3958cfe88ef1ec468942e1865a1db436182850e5e191c23b41d783ae195a165c6c3059504ae3de857705c204ac2ce931d02f516763de859c89671ec46f642e185c212cc2d245a78f7a169a2aec615072e186a259c13505c111662ad855d1bf50b8617085770f7a2bca1f5c7b716010f9e21993150b090b86095867506ae15bc1f3931d1cfa1df42c2866f0ce2086c17085b487cf05ac095856f0abe14cc18185850dde39f409f821b07ce0fac32f85130cfe201440392c9112623342bd84bd08b20fdc215839d0966030c08f83450d2b1edc5ba467f8f6e19b233ac12b0f4a1ef410f8b8a8cdb2cd42728ae288a31144a01465b8f4a1ef468a465786a64e52326c7a51b5d17c63de87a518c916d63de87b71bee34440b78c0689b31ef426c45898c8616222bbc21f0255132e1a192b6885f073c1a383f70cce10ba095c12b0be2132c18185358f6e2d32265c12b0f4a2d42095c5f10996142429785050a6614d42bb85b50f0a15bc9ac83e70c9a197c0958c71094a38da2dac4cb0be216d409f86488b6b17c409f84cb0a6614dc32b8c16899717c426585b506061edc5d045b589961e945d244cb8be219b42da830307ce1554265865b0f6e04d45eb465b899616d42f887b703b60c0c111865a899717c42da866d07ce155418184cb0f6e2b8a265c5f10b6a19b40b5855f07ce15542b783eb0606088c265857b119a201c27286398f6e2cd22dac7a50be219d42da81350c7116d611181350b6919d63d28091176119b63d285f10cda19d418187b10f6e391a33ac7b11c9519b62f8858506061e9411187b10cd9079e272807903cd19b669581db027e309a335c4351129196e09a8c3886fb157c1be46578f462e821d2c885074919263248c148c9b14dc2978c1507ce305a324cffd181d18ee2ad855d18e90bbe44992c902060fdc215839d096212dc22480c310b20bbc08f4639827e2f62033c5bb0796019a316c5ff033118a631f8643166d189e36182d50ebd13265cb84c9177516d60ed8c3a8997113c2658ae303b62cd2227cadd03b62cba1d5c54b0b6900ce0d1803284c315641d5400184c200021a5c34b089d186e28788c68c2b13ec73a43318dfa0cc20b6c35302d906f618b81bc875714c41d542e1866a0b82303c4e51a11180e21e8bfe8c0310f42218de28be31ef459f87bd0b4a179a2f7c0911bed179e5be85e395e617860488b7e8bb3156c2af8c588ba71edc6a345cfa6522fd22dfcb2109ca2b422d2c7bd0b4907d607c870b0e1e1a5c1ac839702120ccc18682d70e7e162c2a68633277e07d447a45af8f4a352a2d6c7a5181516ae3d28e048b4b16942d3c7a5171516961cb85a38f6e2e1a2cec7b71bd505ee3d28dee808305ec02082788b3716ec03341c78bde071a2c9c7a50b2511ee2a5838d08f5164e3db8bcc8b2318ac2f986748b0b1edc2c2458d897a) (ReplayFast.packedGroup 6 0x4b241b58c4d0146219440385bf023e030c08c835d057e15440a480f5036e03dc10e81bf04670f3c15e8d98837f04641ae814910c64b2419f8c4d0146219440385bf023e030c10e855101ea06dc4228355037e0a8406b8229060a23ec056823305332fcc6248d908467092c124815d19da1a9c67141bf8aa2063e2ea92f681ef0d7415f8551067e218c964836b189a028c43288070b7e047c0618119029203d40db80f7108a14bc2a082b9031d06de1aa870317ee18449dd81b725ed063e1aa80a3057e06fc15082a3045208cc12586a10532191432580c5031e089a0dfc355014615442ea87290d42092c114829d0762089c0df841907e64e422eac6450c9609122dfc5050ac6044c60f45bd83021e9c72d457f8f4e359a2a4cd35030236f22a2c7b90a83358c0c08e568a5f34bc0c08d8c86d70d7415f813904da04e40948aff166607a41b58527969606045d5451f86ba0ffc15f45038f4e34a226bc7a719011346060877c80830cd42aa91a5008112de0978bd4895b3ce4402847fa5923d1a23cc67f0f850afe15f83171bd21ecc7214317857e03fc18b812f18dd0c5e15f8de91c8a0afc07f83171bd211e41b687b91c8111e609c8c131aaa1ee472083a304d238ec6c484ad1c690c5e15f8de91a320c5c19f80ff0272304c3dc8e4108f235541ab8331263a36d471f80bd0e56362440992c9137a21fc40388630a2214bc1b092c302260ac412c80a3141e334223ccd19030238d2239c15d23b90afe07f8139057e11cc10d8c051a1e07e46fa447381fe0afc0978c5f1a8a02446fa41f5863207d215fc7a7057d065e2ca85d50b92065a1e7cf09057233b21dec4b708a60ef497b40b181160b0a055c0ab016200a215fc0ff025e04e415f83ce888313c423f4251a7761c0c16884f104a21d7a15fc2bf01fe04e47e18473025e420c220809104363f62239c44103f244fa220c7b31cb10afe07f8139025e0afc1e7cc5f180a37d404881f91a8a086c687436f9c0e0f3c75042bf81fe04bc22082bf1902396c04881f91ace086c69442bf86de0c6407f812f057e113c1d18c7904d2311c79c880710ca0db41348c47187e11cc19e8fbf189d09a6199828505c21b0c16d864705fa09a41c180f70ebd113e09784378f7231f215fc36f01fe113c15f836d86ae0db428892c30efa19bc1c142bf87460cfc2a08473057e085c2b793150e02139c32f82fd08f2024421b85651aba0bbc40285bd1e72028c28f8d2e88f30c646de8e4d08f2201c432836105520aac3af86c31b1911e62de8f390146147c6c642bf874611e40488d5f1a6a3574395921510260afc69744798746393c6de8e4d0e5648544098d8d057f201c17082db0b7a0bf405182be88e71cbc1998edb0e064eec168851108da0dd497b83770be620da227c36f0436113c0488fcc889f1ee472b436f81fe04bc227847308f24c741b74473986e07e4639436f86320cfc23c835706620dbc0fc8d1f1a021cac40992c9100e218c2de80a3017a0d8467e82b1137a21fc644851108e5127612c92c286df346c727836f1b7911e623c81db03f2356223ccd1b012233da239d2c3141e0962227c7b91a4a07e472b4441827204bc5ea8c25183602445f7821b027204bc5ea809117de1ee46108441263a307a220c13906622fe45f58317025e2f5419f872b2592218c1b082b1043a2f82198cedb0e064eec168851b0a2219c43378331018a1afc8d0873c85d7139c74086c305b60bac26b442f8a061d6a16bc5130c8e0b5c3bc83830d3d0dce18c80bd05562b9463c436fa41a139215ec2bd19350d9e72e8f391b2d0c9e56580c915a90c06988877d08da17ec3e4871b093a4e7a17dc32f06cd0bb621b8565085d0a5e1cf91b6843308ac18041f59e720adc718419d8f862dfa0b9c33d055608ac0ce82fa80130ccc00440ff82e604d407f8173173e2bfc0fa8ae1175602445a581f904322cca0fcc5410c8601e427284d104b907d609f817381fe2e145cf8327052e07e40b9812915c209b41998fa30ae203e434b8edb003e0dbc5da86ff16e62d84a358f9f0a4d05ce5c28aff029215545d5809116960db4136401f86b21a5c07c81091d1205cc0fa801e852f03fc5cf8b330c860a5c0948ae10a8218a214bc32701fe2e7c5c281f915fe05242aa9165137a01c45b083730c562eac04887a716962f2498e93bb177a02f45b9426d8f4e2f220fcc0ff170a07a63dc8bc4831302f45b0412d845a09b207fc147064e03fc0c4812d164e2df459f81db02822b5a096c18903f22cac5a1829702c62d643d38ba508ae2dac15582fb10c621949648807025a2b6479c8b9b1f463da42058794825b115c5b5812d22ca2bdc03881e90e562e7214bc54903f3062414b816303f22c84591833d062a0bb4567931b08ae2c94155836110ca201c79c844f09d60642176c12d05d907e60c4814103f2076c0e78adb1d6e04dc56541f98c862d1456881f90b7d0d963d38ae6852f0a5c3dc8b3485db2bac0488b2c852f062414b85e10f7211e214bc1890a8a3b942f087b9039e2eb475b8b00831306245be8b270c86050456b854109ca01e4405888d04ba2dfa0c4c2970312058c5ac813715ee1e9c5d28457263a0d5c0668b6b0afe2e720c4c141052e1e9c09b816303122bac5918b3908ae4c7459280bd1661062609b81630c860c5c0c483651596)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc43140f7825e30dc67b80f71a3a04447b840f799fa12b45f540f3865e3b8a076c43b086101162a882c9045a011497c889f0baa05b2022c32f06ae1b340224043a81e1d7200ac0150086135c097826c802b010c1ae82bf002a062422780ec80bb0d34207805d0d9619c41eb40ed86ba0afc0c481e8802b010c1ae82bf0aa20054076812f01e626f421b40f380860dac00a80ed025e2f5407987ff0202010c1b58c4d188e313c11582ab06c2219440380af1e72028c63c82f9086d03ce021801501da12d407940ed95fe0e5c0f4401580860d7415f8551002a26f4227835d057e154400a89bd03d10056021835d057e0dac076801501ee1ffc2278111025e31ec6238373189d04467be8fa309e21b047b482f505e64d4c3228211018a4b9c2f9875a81ef00541b5804301da0d7415f855106aa04bc61f8c7b188e0cf40e780f30e064eec16880d10cbe31e479c844b100a20f4100817d053e0bd45fb92f70d42503c1d682c081e704bc0218436802b0dac626804301da0d7415f8b4b16c22bfc19e80f316e60aac1b08865100e3ce45da801503d103ce2ef81e881db12dc570404386ba0afc2a8804301e61e9c07b80ed00860d7415f836b189a30945e48d9d023204446e64119867e040c11582ab06c2219440380af1e72028c73282f91ce504466ce836b0232309207bc04306ba0afc2a880f301ee03b4021835d057e09b43d38f610222046608c8e6501a239ca08cc33f03ea087467841119cd6367405e8dcc81ef010c1b584ce81e726f473940ed808616f42bf40d185a23df41d740c18aa21914962873d06f60952056ceed0931010e021835d057e0dac05680c1019f033c322864b09720eec35e8378819f154497c834d06be1b3433883e081833134377931d067e04641ae8f9106c2218c43292c9100e033c0a480d10ade136c22680ed0146044c282811f01860302076c44d0aa211f423d86bb0971034619f835d1f220d8443288070f7203446cc40cfa63a282a060d3ef0e1612e405ac6cb08c502b6021833f06ba0afc2a8836b189a02b40c78545137a14bc98a80f705e60d847d188651f6e03b2057c845100e044c08882490496142c0f081df047902b6377804280a7022c333811d238a4ed2022c6bd016a096499981d90326054a021c35d057e15441b58c4d008601144de8053015a087445e40ad867e0a62029c551137a1512022c35d057e011407b81891f21011619f835d057e0d8443192c900a60624109404380860d7415f836b189a0d54022832f045a02b4154829b1db21af40578259016a076414f8193018902be13e8544815b09f4197833f06c2218c96480ad015e047c06181e90a2e01f436680b4815b218c964833f0a4e0b2405680c3015e047a056c22d065e0d540568ef31cde003c0f240ad865e0d542d282c7037247fa022c35d057e02b40c48045043a0d741194045815e0cfc1b58c4d06c2011446940af8ac602ba022c33f06ba0afc056836b189a0d84434883310ca201c0c480c11ec6030c1ae82bf0f720bdc10e82f503120d545e28c2119da3ce40ae8e61008a06d40be82a7042a103c388866f019d03061ae82bf015a06247b180c3067e0dac626836110d220cc432880706ba0afc056811902921ee410e818906aa30846768f3902ba398433e8045036a05f424080b58aa203040ec8244808b18240798044815b0cfc1ae82bf06d602d415480ad018615143818edb0a4e14bc79a855701da047c40988071e72063e5f78181183502b615483550aa2063c38180ac831f14bc15c8540816b0d5419f835d057e15441b58c4d06c2218c96485450e063b6c293855705a2047c06180ad9eda06da021c35d057e0dac62680a3008602b40c48a0b016a1ee444781bf1cc232a440940b586ba0afc1b58c4d008602b40c48f91016906261ab8f7d057a0a2417a818904b2076406241898d6a4d4a05ac043016a0dac626835d057e02b4051833f06c2218c43292c9100e16fc08f818f053a3df415e83051e7203d47be83cf06ce06243608f4109e2067c1d843cf9efa03246df821d0d823d0427883b18756187a182cf5b17f10af62cf867106e10a7619f8c4d05330d8414c8862831f480c6b741898312087467341898192087465540b5977a06245b940ad8146154429380ad01ee26f405a8a0b031e14f4089880505334b24109c7b9037f37243958e66831f1ee473040f79fd606047fc852e815b0cfc1b0886300a74b240df872b0a91010e19f835d057e0dac6268053065e010c05683610f7203dc1988d99043a0f3a07bc0bb053a1b0420740ad80860dac62680a306ba0afc029832f10ca201c43192c9067e16fc08f82f70b620cc406182f501ea028c62690dd015a0a643dc8c2101a33ce4730404380a60cbc17a836b06ba0afc1aa833f0aa2313429380f706c21ee415485410e063cd49dd8f7d1db60a8414f846d06ee14740688043083903de19f81bf0ac6218c964811f01860d5407a82a10e061512056c8fb015903b66ae81811c99014e1b5835d057e0d5419f8551189a03dc1b087b905524bdc322864b0baa0f5c3be852101da026c12c821300a503b697b85270a82503c0db80ed081903de1b5835d057e028c19f8c4d10c6219496488070b7e047c06180f704fa07a41aa85510592063c9a3429d9f122d820dfcd5f0302393a07bc33f10c6) (ReplayFast.packedGroup 6 0x316209ec13d02e21ef40a18d2c82e305c40a1813c812b0d14064840680470a3476d82430046148404a41718f6204f40b881bf03ce0b6c10487bd0b5d082636189bd05c20a14397851105fa191c16b82110eba17cc3bf41bf827a05c400d8209037e079c3de832f0d861dec2a882db19ea2fb469e87a509ca352c402827d04664b2495f423389ce0a0a104c1390279079e3de8d48837f1ef461e4171827a050c0df413d9676006c29a81e715da1ec43d28b4f16a226f47fe830304fa14445a3817116922cf409e844b068a032414941e78f7a2cfa0dfc7bd0ba504263d88d48803704bc09a801b0f7a2d52079c7a51b01037e3db8d7c804f138c29d401b825e006a00fc0270375006e10487bd026a007c5bf80f3065a037c00d812a81e7156c00f813502522b5c29b8b2702122e0c11980f3037e2df2079c57301e5042609a801f0ae603cc095401f826a042400f8218821304d40f3821881e703cc30d40df86b2042434b80f90f9217ec0ea80de8467131c5c342318f6236b210cc7b11711084e3d88df8841304bc104420b899a131c2628ddc838313ec2a881c0841304d42d341e98a5220ea0f2c4bf177507064de84fa82e32d1c25f8b48803703e434b85fb0ae20d643b6810903ca1c2c167858b0442165c0ea81c102e212bc25185790035079e19786c30e7e1a5c771840a83cb3bac1fc858a83a7074c47d41e1897e22520efc5370a6230720dfc66b09c906d625f857a82b71bf41044123a342189208ac1b50c2904161a3812281af152c25d40a1867e07d200bc017026a028205ac41f0d1e1f72050c017044602d405040bda8d6165431240b582862bfc5d581811665028600b821f02862d2a04dc1ab2251005e04d80b5017a005c0948c05044232d410d8d451af6005470886150c3603e40e085df0db21bfc37c80c31b523ca40ad82cf0456212c0e488450ca637fa00bc0bd002a185430d855d0bbe03e40e080a10ae20d643b68697025e04a400b833721f218f412b40bd802a02f411084610136086c05a86150c36384406b8d4518be35ec6028149022a3ca46d481050456381c7ca856f0e024c542738dff27de0bfc261854b089a034c47d84ba822b35149dd8edb05a237d447c808b03e2503c71c4105868e35ec7948da901ef08ac0bf872b019209fa07ac1051182045205ec09b002a343c30d8c5f1af602d407b8d45043a11842098df502ba001421d8ddb017a035e09c9354817b00547088d0f0c8235ec190814909f202f46ff80f50fa6077a05ec38726c60fe420c8ef90755026e00a8791002a186c30a80bd0136087411080150f66349c63f8d65002a060472c409b802a186c30a809b017b070407c85df01861b643d986551b95026e04d801508c20adc18a87b31a4e31fc10d833f1326359204dc0150c2a1db40ee822706ae026c2b8869701f204a410581be8137005430a861b03ba089c05a81e10f6602f476d93bb0a221474107820b01362f1a05ec0150f6631fc30a861b03ba02f4113409b8e060b4411880d70136107447d83910051078600a86150c36077411387b318fe078438193bb0c4a46841688bc683c3005430a861b017b4c7473480bd1b95077e35488b68393106499a838d0a0106fe19b90f8832706e40c940e7800a0f6c1ec907a8023004400780e6836b177c30d40b5816a0afa0d4c1b5037e06a40d9908c837f49040d390d4837306e41e983d483730f341ec83db215906de0e482e6836b49ac84f81ab2441067e86182b5078e42ca0c9d33d218105360fe814c82a7146429084d128510466199876b06b215c407c838303aa43e207acdff1af63ce460240b5828603fa00ac01504e603fc0a18316815f073c19181e680bf0d140294015802a04bc00a81350231005600a805f015e050c68740af815e017c00a80f4815f02bc02f815302860afc2a889bd0286005415f8e0f1d2a0114067836f1b5102be02f801501ea02d402f81530286040c00a82bf1af6062409c831d1c2630141a48567043a32d40ae81931b523ca411582191c0e20546ff86c105f23bb40518df51bb602bc331860f121e204c41887891fea06d20c9c0151af6087415f8139180a064c17a82d106a606247098567069203447be8dff1e722014964811f018618449d78235041e07620c9c2d10312384c2b383491af6064c964811f01860a24383900683270b441a98cb502ba04e4602831d100a20d479c8dff09e21b049ad867d0c6e19140f18157039a1d841d58497087e085205ac05f002a02d407ac14318bd02d602f8153028603d2056c4db089a02d42b783e109721c2c35d80ac81eb005409c8c051c1e35ec10e8cb502ba067c6ff801501ea37d207dc4ef10c103d67078cb50c1a35ec78482bf082600140c9843b01f603d44368dda833f1a9c0538f3925d2093a0c9d12b000a477421284230c4647848eb91cb07ca10620a9c05f0286054a0c7c2d5045a05b6195822508b9054e00a8d4501ef06046fa405f966603dc02f8aff043e149a07bc01501ee046409f821f031d046600a8b8481ef317c09f8bd480bb017420786450c961aec12c83d6802b0054281801501ee147c68c81891ee103de00a8b33025e005407b8d0119ee0dac28f8d19189a30dc0a9811919f9054e2a889bd1ee1046619e82ab02320d8207bc0150a3e34641b58503166603dc13e8f708233)) (q (ReplayFast.packedGroup 6 0x17fc2f982a301e21032089c55904d222540a44111895215645ff860318020c8c0da407181da01bc1a58537090a04bc1a7854d02220e8c3608f691f4613c40ed807105e60c4ca3593110a3611f40518113100a202c964888d0e560a4c15c81811b490d3e29b848502e209e425f810d04d23504048827304d909e629b855904f2098c1a6843d064615ea1a6cda51be248546ba42798c0209e2134c485097e0a7c08681811a8105c62ac817118b612fc2bd88cd100e12ac131826903b50d2e0378bed01da2ffc0978bd101220604259827317cd010e021873c869308a4480810485db2f441768bfe822b2ffc0589313020903b610c87bd0f62143c2b9861506924eec32f811504fe01bc19b85370ab212146a482130f86022c21e8091102e4b2410387d1119603b42bd831704764c621a4c7bd0f620d24262812f04fe143c24293191a920c5c11d82070122084a1a4c12f04fe08c4064834500de0cdc29b84070f7a10f410940f7855a03da19ec7bd08ed08c63de8230866f1ef433a4335a42a2c52199c72b16da1f0c59e4329862a2bac0ae8ae881ef0d1c07b43239196233496488070f860c8a13cc5590af6232c964872b1b4634c413c8da4864f2f9c5f8815d17b50b1e46588cd2592201c39582c686470b2c5f6406f827e01ba08bc7a5192502763d28c9e80df04e42d3813905060c8c037809d02721ef49bd83350aa6028c1398ee508221a8408b8299967e09865bf87c3102e20fc1028b26822f316c0b8826080df1ef409c82830c022dfc1918ee5027210443508555013a1564242857326f6487c052857b11964b2414c93bb00de045c051826118b637940488d40862f1ec46ef42798a660dfa04ec317064604e409f809d03120a0a083c7b71c01027609c813f0506459420885d1066a0d5c3b68107154a13841b686b5073201bc9b993bb013a09e2191c13f0272086216ed363070e13b41fc82dd0a290afe109850f18c60afc3d88559090a377c1cf83230a12141c24a88b111661f4440d842b17be30aa191c559080e15ec1a288cb1b5a224c45593bb092a197c286842a86431ec46bf4317827e04e42d341c1838203ca18ac02300362bba11dc4f1070e0eac9b1841907da1adc1f8410d9be612fc6f840d58476035206ec12f18c903661a2833f1b55035e38084e70932085a069c4f10eda15bc22680dd01a6036408680d68383070426c430b863e2052076c56101d90c262b284a4860b08649aa41b9897a06e217cc4d91d290bde37d8450804708e401140e584720392041c5110a7102060418003010107361c381cc85c3183463440278656004c7be87810c8a184c01342d781464e0216ac55f06110b3e3d88e02859704f479c8d40857f111421e8dd6855f4c7419882ae821b043415f41db97a230d462b81db187905260a48d0b1e7233e20a4c4e5029237940538d7285933ce46f842c78b9e368a160c6071bc50afe2a5852d07f6035a059c0b3071e110215ec6970fde18ac7b442b99a7a34fc03c858881f71b0427880fb070e0fb43258414856f0c2c31a41538472054a0f4c52b03d1054e0a18152855f2fd43958c028557382c0648dac854f0cec629429f9a1612fc68640ab85b60cbc3b580ab05950a7621e8dfa85371cac6d542938aee3432136cde7097e37920ebcf1b048502ae1168e9d03ae02aa0efc55f0c75075e08681d682a7008c10d815282db05b40a9c15303be08620a9c1530472008c361821f04c610440b7c7bd16fa2c9c56b816f16fd093e19f834516d1077e11c821f004507361f683f50c3a172c2e48860832f0d3c24f83f482db08e410d802282d73c4c43a4155878a4a6a0a9c2390046087c1414149864614dc08940af8f6e2efa011c0e5027a006c0a4802302a610cc0aa8153086602bc1278aa50c920a141a382d5090a088c0b6826d00e208bc38f862702d61632057c7a51609008e00d813d029203940a980230a4a088c3d88235166d008e01180ae82a7164c1a8876d065216141f5888f02a604fc1a381df069607340cb41df890a2edc2b984fd07d603843db8b7503be032420386910d1e1a248df91c1238617241129378832f1edc75b8bac831f1edc58d41558446063a057c3510446089409f887f05aa098c4de82850a2218dc0aa8197159a2c1c0578b1080470ca43b680228293086400d85730526052214ccaf30e562da2149c555137a0a0e3de85a284331ef410c427f8f7a318a136c0c9064e2dac0ed8b2484971ef43db8c6081cb0394111824a84ab1ec45e0424b827a0394125825502862cc40ed813f15bd09560728143003604f4072824b04aa09b43d88d2303021ec4729426d973a098c21681810811095e5f48181183109560a18afc8497092c0a180e484970394095824b049f10cc1318592849704ac1a8856f07de0f9a11ac181175d08ce333866518e9039609e801b046a1ef4119866118ba098c07282c484671ec43de824b0256093c1198207012237e2119c12b05b61e943de86c305d608cc2088d1502f6076c605424f85b6318c2f886c30465092e3d887bd0ae6070413186ef042e318c6d6865f1bf21f0c0458181102e344c41f8221055e118211ac13d003608d211ec7bd0f6e382211ac5730c361ef43db821198c208442f7859c842309cc68881811bed082632b8dd483cf502c43e41bf887a11146334171887a) (ReplayFast.packedGroup 6 0x15bc25a823912ea31642558c4b18b60fdc40288090456029c2918893058610ac02b8089073a50d425880770892144c22a809906ea00ac0bc85dd074901f62ec84b300fa2fb2022c4e70146030c98a82f31f460ce41cb931d0bb2076c04a8045023d028e98a82fd05ee0bcc3808217077a114c35f877a812b12cc5f682ed17cd01f608a8bd080e31ef4038802300de35e40728aa5050a098c10d8c030c6e0b142da8d0c80e308e43de802305a601bc038818904e6350c6f98d0d0cce073c03e809501e2059c62e40959be606246a18ee51d6e317203ec1891a8637cc3338167025e3172038c02305a601bc1628b830272300c0388d4306da37cc0fc8d0c80e3300c1cd8119074101be01185730c2a01bc98e807101ca1ef419040718f7a086403885730c2a008c037931d0212157413f80d3059e04e419b8f39100a4b243e1821280e315cc30a802300de4c74084855d04fe085c32f820706fa084a037c7bd0cc1017e21c8522808b51540a44043886a0df41778bed100a0b2a011c5730046010c022821f05f10116011821f0086008c037855909f61ef43d28c0b0a6e01140e08d810b4e05ec44780ab088616ac32684bf0af6232c964872b01b9011602185a7008613ec02283a300de1ef43d28c0b0a6e04bc2f8805f01f603446f0864d098a111404a405f80de010c3de805d8f4a196c605817b03f237ea022c06f00861ef43d28239053a01c2021c04300ba01140a1816d02e101163db87bd00ba010c6be816d00ba1edc3de80230ae6186c0218d7d04363444242888f1bfa01bc60385371bee10f42ac812f049607e42bd859d11960114964829a80bb008c10f802300de017c03e87bd0086008c037805d064235d45f8818906da35cc0fc8cf880fb008c037805f00de1ef4254804300461564242812f00fa06241b683310c02028c05282c70af60a7c08681f904d9028e254855917a2300416381b480fb1ef425487b106ae1564242827f0642084c98c887f05b610f42bd88cb259230ac9dd870300fa19bc12c80c310ea11a415f405d86ae0c3c606887f051e176c24e40438046087c02182830ae6010c30d802300de1564242812f04961ef43db8df7180e10f429b80a3043634440fc859d00ba03646d580c9080e12f4105821d0399028e29b81071bfa05a2021c023043e010c011806f00bf08640c4836d02dd010e0a18023025e010c29b823900de15643de805f03120cc41b68601014a0b1c2bd84bd098a12fc06586c11ed2028c36c80d51b4a368c0fc8cfe81ab08ac395828110260aa415688071e820b041048619190a07e465840cb869a37940fc8d0a814b315c62c81f91869017e3d887bd0046010c29b8559090a084c21e805f04a2380c98c816880bf1ef40118213087a010c097827f0f6214dc2428231055648541a28407059e131418b823b040e07e402f40a386da0624217937280bf086c19e4043804601bc3de8043043e2b5a021c143004604bc3de823900de2ffc19b860317a20624198836d17fa2fd45f385330c8608ac1a280c9063a0abc2038813098a12fc422888917f6300473686c106f625a42208bdb064e028c15682488047017c06585930196017c01180430f4a2d9a021c06f00be008c02180ed1ffa02ec19580cb0f4a079405282cd044a04d4111900f15ce0c7c0808b5117762c7c5828b39014e16dc79c815d068e073c402916d1dfe035207bc7b10f4a367a076c0cb00be10ca065c04300be032c076813507d61edc07c40ed8196017c2c240cb81ee010c02f80230bbe088c16693bb1db61c0c2368511019604f4076832b044a4af480791a106ee503c7598c291932060464140cb81ee3b6c28893bb08da1c0c02182cd0ae6017c037822300461214089832b1ffa089495e8f81201e46841bb940f0d423acc0658acd0b6e2c52089c0f70086017c2ef82230f62149459b8235169d03de02f802301ee044c0b8c7b716c5044e07b805f0086161409a83eb0d2a09bc07ccb4d175a02440c08ba104e618e207bc05f004602945a980a50086017c011806f01ee3ff4569853701f1044621e8c4281f304f41a18023062a2d7406484bf080e10f45ad40f7814a017c076c0230f622d92052c04300be01bc05280ed167a03dc7fe8ad115da48545a340f78f622d3a076c0a50086017c03780ed1ffa089407b8ad50a6e15645b784bf1e7216dc40386a1119a3e042bd855108862daa07bc0f901ee088c1158ae9055a044207bc0f706690446194830b15f503e656680f7159503b602f80a50086089407687b1163a03dc58140ed8f622dda052c1350085017e0a1804380861ef43d28b8b00860a0c03780ed00861ef456b80f900be4eec32f8b3f014a09cc2f340a5964e2dfc0b38af280bf12142b98b3f00be0e8c052827915e5017e5b48b2716fe017c57940f980de03b40218023090a0464078c0f90dfe1a5c3de80230ae605bc15e946b0aa2029405d86af0e7a1d243a391930d164642021c7bd0f4a010c0768d4b025e17c405fcdfb012206040bd82730cb501c660585370ab216ac0f080be80871edc07680431a8e04bc108404381da01bc2ac8071025e4eec1688edb0e0609f42888f35008612a40b886a1022203c41398269022615ec21e8d750b6e37c2089c8cd0646201c1648d7481e30b443818f35022212a476d851104fa4eec300811306ea))) (q (q (ReplayFast.packedGroup 6 0x496a08cc487031903ee179899481eb04641d3811b047d033e3af81770ec902760a2812f0026086c111809d01561ecc072409d8446027406880130f66029204ec223002604ac111821b0442005c07f801301ea033c30d808b0cce03ec40b883f04061e6c0be817f013a090c06d40f58116199c00b80130442086c11187b30f86185430d88170c5a20fc07a8202825702b43d980ae8253068c247411fa0760f148874119874e04641e883b9216d046685683c524ed03761da8803024d034e06987b301b20ac406e41178ad60bfc0e881d50926033208ad3c30fe617f40934113860209140664111802604bc09a8304821f0b643b1410d826e004c05187b3026a032a084c7a70f7235a205fc013017d03b610f814301d9041e21080f281bb037418c833b11e2029207fc01308c103f621180de81a71ecc06940fb81561f0c05640158bd201449cd40138026005207cc013038503de0098c8681eb004c4c140f38026467a078c01315fd03be0098b3281db004c5a540e58026359206fc013088d03760098c2281b7004c6d440d98026372a06ac0131c0d034e0098e6881a3004c62f40cf80263842065c0131bb5030e0098bc88183004c5c840bf8026349a059c0131a1d02c60098c04815f004c72c40ad802637d2055c0131a89029e0098baa814b004c63f40a3802638b204ec0131c2502660098e2e8087004c715404180861eac0204095802638440a28b8881231dbc3b880c48113051403ec01301fd01de0098131028a03fa02fc05f00e30d5c066405f860e4bf200bc013002d017602e805f21b20f64864405f87be0f6c959405da1a64ae41ee92ac80af064c0dc805707aa0f44943405787ba4b32022c6fd0b71010e02187b30f36385a021ce770f4e3852013c7ab004d01063d087b91c31009e3dc8cb680470cfc153401d96462d6c0c08aee8037456c89184912291006627082b706e1004e020801302a600640a181708033010411280130086164c0218013031e0104009801d1b8e0cac11c801b0446403c10f8351008600646ca8eb2803b004c0218584803708e4009804305c6004c2c980198dde004c01180ae80270104112805d00820114021812b003200740118223043e039400d813d01ee02741958ffd00261544013900f0ef6015c03887531c7219e402f808b022208cc2c840718e0a1d8c2fc83fc80bf1e946c7405d86d2010202bc7a509910066020813500ae0cac0228043025615443bd80130e0a08e41398f7d02ea04fc7fe801d043e0d8c1b480270032045c02e85430a6e01bc812880525921f0c3d28ce08033077c35085a1047201c43a98e391d6601dc29b805f037e006403e843d0f4a356a03ec31f01160d1c03c9025100a20249648847023e030c1508229049a05745964079814e2e9a00cc1950aea006420b823703d1017e33c80050b2205740a78b2d00be2cba03bc7a515cd01c63b185f90a9d01be0538b1480bb1e945f24057803a010c2194045803a008c02187a51785007602080230606011409f804300ae0cac11281350312098c00982730f02403c37f8637003a197c2f985ff00ba33ec09e8c450302362a02ecb4900ba01bc1668eb3162d01be58b8b31039e0c7c0ae81e3106a20f42658b7080bb095c5e9405780460104181804304a9011602083030046010c12a813f1ffa089409a82f1173a2b7c5d98b1715fa05b45af8f39100a4b240228b3106da04cc5a44045863e01e432180f48087050c020c57300820be43de85730082186c011823d008a010c06f80cf01c9011602082830f6e01140208c070ae6186c02182731a220174125855f0aa2008c11e856f1bee06046a38e7d06ae02b433786710efa041c1dd870b00ae017c2cc873d1bba03f40cb405d808204bc14140578c9619141dd4045808615cc020861b04e6008c11e812922ca04e4125864b0c8a0f8c1ab829880871edc0208283027204bc125859d180e37dc04881f91a8e086c68840418f7a010c037804101e62a942d680710382169c175805680870104038806f00464c740728d75262a0bcc7d18d770a620e5c620855f042e197c98e813d0e0215bc5aa84e70272010c0c08d7304e633e2020c0410b4e0104037805d027216b429b855100e2116409785f100ee02542d580a71e721e944028809100e37ec9648893114a233421e807d0af6011404481d90c8a030432f873d0a1a10ac1ce8e790e8e4b6a04acf171efa139c3608f6901f602cc32284550276087473c87ed0eb502267be813b1cf20ea414480c505ea0bda03bc7a5017e16ba02ec05d043601da03ec0c301b6047c1a2864c80ef010422c806f00ba0e8c2d581390b5a05ec09785f11e72201444987a50b5e02c46fd405d808204e402e405782f6196c272880b111a01e429987a50c8609746fd40458f4a4bca020c23900e201bc98e8217096a0e5c2b78701262a0bcc7d18045025609cc14485ff0bfa17cc02084a915ae1abc812880525922bcc0ce8b3e80831544020810f2832072c7598c8d04c230b2022c071262a0bcc380806f042e139c0518045051217cc077404580e201bc27380a301864c541798fa306720e5c98e8239004604e4022860100fa01dc02b8de505aa315a03bcc3d05aa350202bc4e70146030c98a82f31f460ce417f87010ade0e5c02b82d504be37c202bc5d90186139c10b865f0e02) (ReplayFast.packedGroup 6 0x1049bc90b3029a431a006c2230436088404e816d028204dc00480a9001600ac02b805b076e0ffc0ee800d018e3a9c81d908b1d4a3acc039803700aa0b9c172807f04e200f43f190d70cf617ac0a8400d8446086c110809d02da050409b80090152002c015805700b60edc1ff80410c3a4de4031863703da003403681a1027a42ec84b81fd084a04cc0848d3e80db1a2484740679132037a031c5f5076e151c1ff93b911f2106c07d83e91cbe50d40319089210a423c08c909280c704f485d86832171016e32780b68083088402040578446086c110809d02da050409b80090152002c1db83ff000a41ec08980418bee07ec30e864f083100ae1db854707fe0774304800300563acc766805d05ce0b9411c81590cba044c343907f117600f6116867908da17f41aa840080570ffc015800520de40cc08980730cd241fc01cc8bb08da50542fe8501083500ae2dd86a30d2240e2001c3b707fe0774025802b000616ec0314003876e0ffc0ee800500da00d487a90f307120e2c2f28003022e43da001c1dd07fe00d475d85470072000c017866921da43fc04f848308da17f423280c480734cbc87f94150d1a43f201ac04b00e600b40f793ac8057182402e81b1035643cc039802d00fe1f8c3f29375113600f406f812f084a1a340aa91d280170ffc0ee862300b6010402b800b00ce3acc17382e5047209c404d814b0056012c0d881ab01ce43ca015c15920de40cc039816500fe00ac01c803520e64154a278c9d259d05962f280550fc61f9433d889b030e037c04582e082b3069481a8073006e4dbc9bf414b829640ec83d8073006e01fc3f287e91136209406f8165084a170486b8155a82a00820a5c04b029643ec073c073005a039a0a5c04b034600c4882807301cf01fc3f294828137026c8269139034644c204dc09b2082069481f409b8362026a005c0570c46002c007904b07ba4572007c3db07b24132005c0570c460ffc0ee814b1d66481c17382e507b60f64073823904e240ec845800b00e600dc02a800f00fe4c3425387e30bba435c33d815183fa061a0a5c43b19ba1ee465940578c460ffc0ee800500ba019c02b804d029616ec351903907be444a0a5c3ff03ba445435185b30b821714a2792af2566003c32892a526190136824915707be4552020c05b0c46151c0ee857d09fe0ed434082730936024c033802708760014020812d2091010621d827307fe07740268fe7222a119435180410b660542026c04d0c16022c648412da26e455c891915b0b76071a013c02719b9016e31183ff03ba09cc049806700b6033407583dd025a453202dc05b07960f148ab812d804e30c4648808b19b903f60a5812d0062068c89c910501fa01cca05889a825b04b4898414b836206ac0969128825f04bc91881a323e904be0d881ab239102a60b685470442086c111811f025e15ac054412f84e6010208fcf5f0bfe19dc318841a815302a414a40b787124ee2030d3e1222a455c035807303dd016e09580b72186108c589400987fe05b404e82210436088c0ee81710c46002497d812f00b6019c07a806101d6047c095d0490786413208fc0b7218640ec83d83c10d4643342e2846f21b102de1e18005016e40e2075d0b7206e411c05b907480c303d403080cd01d60f7408f846f23ea453435185c5254503360029297229202dc886406180c20f141e5915680cf32bc3dc8cc480c301841e28b5680c30014033911525621a8c21485c70b8a32f494092b308de05a202dc12f25f6188c1ff81dd00c2164400280cd006206c40d6911524be4a5c8ab807305221e0c214807f256a46ec3f1937500b5033697d86232166412486184290c1e0332030c12f25f6188c030812b1c720a443c181850296413c826904708420f0c066414b8362458c8b09125229a124421083c51c3904ae09792fb0c46052c0d881ad02563f4c92b8fd125420b9c172828705160cb418881ed0d064a7a0a5c14b084603340cd80f507820f0c8668ea50afa11ac13981bb008203ec988414ba16e1a1c85d412f88da3d7c2ff81c8819b387c3dc8dd680c34bec311806120ea40fc83d84230786183470f4061a5f6188c13980cd00c204ae1e2812c80c33d4c095806123ad033671c829105ca0a2c0668040825b108c5c641178096108c8f880fc801308840b681710c46027411180091d660b9c27b8092822741bc83a813d207d031e826908b027a42da02ec005262e0172049cecd1d66018602081170265017680b90868017481c06380e70296015c1ff81dd07b60f6481d904d211601cc01b805500fe1f8c3f4867b02b22094049816504a6160c2e085c500c2061c010805d20d607f4a0a93910016465a063c16901d60f641e090b6801308840b681710a8e04dc04e821b044605bc47c841908360e3429583f9001204fc06382e705ca16042378471025903ae1ee83db02a9031e07d8623018e038c19686ab2655031e020811301d604bc0638796825f0eec3f940eb81d605a409783dd24ad05c627481cc82df088c3288221013a009c58d416d84460274009830482d3067c15a83df07924a5a07ec3c501f9059e03b8f31024d054e45d8149a6f201dc310413fa6ce32ba09ec42301e504d60d2907e825b0cb4096413385ca1a14173412f878a23ca095c12b20ea06cc8fa412b835e06b485b411b88be)) (q (ReplayFast.packedGroup 6 0x160428e856925d607ec0138037005a00d40cc800d22ee46548cd8031035a175a006c00d031a45ac8c7848b231900de33c8036806b19e40168033025206b401a90ee806f418482e811920c500b68bd800d22f9009e8b7905922f2009c878402b865a08bc35c82668053088c110809d02da151c00484f300b6086c03b86790ce611a400786930c260b74048800704e61c841ff81370282077400a87470d32160428e85210ad223e497581ed03e607ec188835b04e21ae40158199005a00a48429075212e06842474029805247248eb81a7091d00a60948029243100b633c802d006604a4014921d006e121c9124033800a04f400691d2805b19e4017818d0066121c01690788067424c09e90ca805f423c09e90c6805b062c0c6887d090e4c8484d83fd007500ae33c802d005600bc019402b8cf242d485f90bb005641a2017c6af005e090401cc7a716cd00be852840520cd00b633c802f005a00cc01492e124e210148d840378cf2063493880f924cd00ce0028b8f11a2306403c8b5e805b19e401680290b5247e48fb8787178500b633c925524b2046c0c64029835a090458440158446088404e816d0a8e0024279805b043601dc33c867308d2003c3098091026e0052013c1ad0069006e2f68116802b151c2c0875f0a4223e4246815703da07cc992400f8eaa207c2c0851b116a011416f400d8bd2045a003c16d0012151c0a0809d0442086c1118007001a07ec00592eb09e614742c0400d8446086c110809d02da0504004800704e6151c007841925d6193c28e8015001a1d342c0400d8832503c00d84f3092e00348249047209e41141dc814e801b0ffc006401b8a3a41da006c00d0059003e111821b044202740b681410012001c39083ff0b9a005433c8673001e4124823904f0842009c0a780f309e6184c23490410d26163c99f819904e2055c02494510035009e210903f076e0f040bb904b20a608343ac8753207a09ac82882471171003e10d822102da0024111809d028204dc00385cd002a19e4339827303a6151c1ff800f004e13cc309838b08d21a4c01986fd0276163c1ad80e10b02019447c802903da07cc08540338cf21c84016858f267e0664138804928a2006c8a9915122964484015c48b0319006e33c801b22ce1014893401b8bd2063400d8421005500b633c8033025200b40024033a26e44f489a81f70bda0144015d1f101bd009e33c813f0c3e053c2fc85c2802b05240b3400f8b9a0edc00781770292049a007c3b70b9a187c2fc800f225a04a489a400f876e173430f85f9078a00140949136801b0edc1ff8419092e00341e283bf228500368969135229200cc8a0400b83f61fb420c400787fe077400580052092439c8ab8031036216ec30b8161000e2094152806b076e01341e584df019a0e543f992fb0259002e2a383ff03ba002c97d811f001a003c8268687209d003e007802722c2108400a4027804e06c43439132804f166c013400fa29a44b487281b10071003600683dd078a4532006c12b208d002e1ff81dd0136002c1db800f005604ac825800d01d500ae1db83dd078a45748a6800d89be09cc06e848e8017026c1ff81dd004e002c82091390072438a005c09b0e420774006800a804f1a44898400d87fe07740188069011e1f64990889d005645148328387027d002e81f903100b24132004c3ff02da04dc0a0809d0442086c11181dd001202a400583b700b600340139049208240fc81880370082026c82685bb113a179430b881d1042001c03a867b10e21d0c0c180df04e23adc17282b32085010682483ff044201049bc9047020e413a013c00d0446086c110809d02da050409b80090152002c1db83ff03ba009c00293e1226e439c0d1808f0fb21f94990808102be227411c806f22ae06dc05d80e322f5009e006816d0446086c110809d028204dc00480a90016016c1db83ff03ba011c020861d26f217742fa8027005a068c89a913b03ee00560338014805b44a489688d101e5009e0258027225a505c8994027805a0edc1ff81dd00d2009c8a3915122ce0fa42eb915e804f505c3419135229e013c04786510fae009c33d936080974384872808721d5011e04d8691005500e601685bb113a185c4128007276500ae89c90e92262023c01687d90fca4c84040815f00de08e405d911c801b05b4111821b044202740a08137001202a4005805b076e0ffc0ee802b001a00e4023804b04e6024c01a8b130846443a025c61d26f2177408b80550062012c01a9101265e444202ac68923ed012e01881a3220248cc039842500fe1fac06f4047809600149f080470c3a4de402a81a3245e440c91d807303ce062a02ac06b0fb24c840b0815f0b8a08e40db80e305d2498a01cc00d0096088c10d8221013a05b40a08137001202a4005802b076e0ffc0ee80410072011e02e80608073151c01c83b707fe0774023865100aa1a2401e405583ba44140498034808f151c9dc88f9008d00f688b9211034600d2006c2230436088404e816d028204dc00480a9001600ac1ff81dd00ae003401e8041218640ec84580730d4619a42e090d7282a435201ec05b076e0ffc01e80c70c3a4de4031806d0ca204f40138425217500f684390c321664de404b90c6801b05b4111821b044202740a08137001202a4005805b076e003402e90872072) (q (ReplayFast.packedGroup 6 0x22c0818479037a09d476e402596da2c940c08b3c802b115c03e8147049e151c47f84bd0ad612240988011002a2ea45968b45174e0ccc06481cf102e3aa441f86d90402197c0934015802a00765a48b47004a009a00ac08b0f86205c41f801480332cc400d8b2e802b199c101400f80fa04c400c80010282051c008845715e62bf45788aed15962be4012810115f22bac3d9800f16063f2400a81730039004e09b800c800f00145828137018500160028001167100160028b8b0d3a001c5a88013043a000a009c0050a7e2e2a003c181176100160a380c28007008400a807d0026000c7be800716aa017c01c400380fa004c7be800300422c34003805f0051000e010807d00263df400a8007026e017c0a08005005a0b7c0158f7d002a3da47d184eb0d8212840ad864505ea000c0ab8402800b01f4009827302823df4003805f002a154423a8b2702ba001401784eb0d8233ac5bf8387001d00be35780bb0d1e1a24348917522ee23548b9402d802601f47be800700be04dc0a0802b09d61b041d580ce80570e4c1b281f501420d0458240298f4e2c7a013c44b09e9006e2b2801b0896032401284d5023900860a3800c803f0514006400f8876003a00dc4c1001d00660088114802f0bec009401582c6004a008c015002e00342b7870108ae137c1cb801100ee160400d80d701050046380830309be4c7498a82fd05e6001c16c810f038a0992006c021001a004c30d801705b60c12006c011043a0084088801f0f66034400c80db068a000405980130c361854055800d042e009c06a400d8cbe008400f87b3000202cc05581cf0222034400c80db068a190400681030ece004c30d8615015a02f4045820500a6049442080d510321c04082827b010900660088021003e000400687b30166044406881030ece004c30d861506aa4eec10e8703015a197c0558347039e022c09281ff069100460108001044e004c010861b0c2a00440eb80168023008400f87b30002044406880130c36185406d8227263a004406480d480230044010801f0f66000405980ff0c82004c30d861506ae4c7433780ad01aa0064014802b041e06a2015c46910fe005a014c00f100610ec66f4019803e1ecc01080130c36185498e80d5015a0044337800101fe048c8b88ef90eca006400787f30876183c1cf92968033004c010861b022213e407b80e123561a448d74011803e00843d9811101a2004c30d8615042e4eec06a80db0192004407b80e123621a248d540118026008430a8001044e4b0c28e80170c360d5c43f801f0f6602b49b984e10222034410b80d52776036c064834501fe02cc32081390162004400c803f0d8e1d9427c83b5001e183c1cf929e8023158c0088029001e1fcc21d829680530b5c4834011802201ec9a88587005213e41f984690c5e0852014c00f11d610ec2b6402780a602b200fc001004e02fc0888013003e0292013c0210026185401380170c360d5c43f8029005603649dd8703051a0964074816a8057008400981110c2a025430d931d04e2034c10e80fe805304e4013c01300420c12012c39f001d00860a180ed0002044407880ef0302029a00fc0af03020392007c00f003e032c0a28b7a803f051c0a180c0801f00940a2801f021a003c5a0807d15ea09cc59481811719007e01287b3004d005626f8014801f00940a287b90042007c007818900f9007e3d3801e804f05145ca402580261ecc0514021808605145c9401f972e051404c401b8a26295200ac145011a01f2007c7b31729003618d83250165001e00082268007192c2334001813a01f4003816d0a8e000c0f8841b07f2106411088f903d604dc04e821b044609cc2c080010017002c5c487ab170d002e3dc87b31795002657987b9160100062798000800f05b42a3800303e2106411088f9000e188c1f48580800f507c1d984d28003134c29585db1946116c275930311fe096c000876102ae0d6a001c16d026e0274110821b044607740048273000e002c001800d0cf2123c307800f00ba164497d9297085200a2007c60f0cf21a2490890d703460f1401292fb254100361db854707fe15ac22b88ff052a137c06e80f5001a2c4c21d80cd08520e7c2138c8f061230ba006c54711fe13ac26f856b0eda3acc02e8ecd0ea21a3c0938021117611b400f40038016001c0b6800904e6151c1ff813702820274110821b04460774001813f001a15ac22b88ff052a137c02e80dd0d22031c07e812e801b00346eb87a71c410036006808b18aa1e9c636400d9a761e9c6a8400384e6151c1ff81dd024213cc33c83f307ea4bec1c3848f00ba00ac00780030019003e86b803d2485003609a908e8017001c0b6800904e60274110821b0446002c1db800c8017006c1ff817700160054093800f091e049c013802d005e068c01481f7084a48ba017c02b2166421c865842903fa1e1c6ad402d800a00ae21280298bc62d12013c027000a41fc1e291f6804f009c85d908f218e0f040d090d10eb24282013c1a324660f1491d400f801e04fa00dc1530cf1003e093814f001d00562fc84970c3e173420c400f801e00540d192332476006c9234015805e42ea007d07f006647da006c0090c260b7404e816d0282086c03b86790ce611a411182210a8e13cc02d800f005602ec003827307fe077401480150e8e) (ReplayFast.packedGroup 4 0x1a0514003800d002a004c010800100122bcc5938003170e15f45bf81810032002c59f800509ba087403892c3065e2c342fd820f16aa0b9c209860d003e0042001c0090042006c001821d167e003c0008013164e005c579401b801e008434d401781722dfa004c01b003a08743dc8b1b0012003400a8547004200043d98bcb0f4e00142b583572586005c107867108ea0b9c759801fa34602d200ec01b001200043dc8b35169a06045d6401b8f4e003a004c0130f4e003c0108008800f007c00a80130042003400d8af3003a001c010801f0d35001e00d801f001a0644003802100022c9c0098af30032000c5bf821d03022cfa00dc7a70036007c0068015003b151c47f80048037007c009801d00362c0a00ec01f001a004c0c8830c80370084009801f15e6003400a808d0f3e2c1200cc7a70f422e1a00ac0890019004615d8472801f001c009800d001e01c436c807d031215ac22b8547002223fc24484bd028e00545c18b6915e60e145c040158f662ddc581802317820e045dc400f8002004422b80e1001e115c03e8147049e151c47f84bd0ad612240988011004a005400c8ba9165a2d145bf8ba70666032475492c904ee18ca00cc01d011600640138b8300362e02013c7c31032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32868 : (runProg 6 (evenMask 217) (s32868,get4 s32868 0) p32868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h64 h72 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,Z6642,(R u1 Z3 1)⟩,⟨(R Z1170 u24 24),Z4479,(R Z7542 u104 104),(R Z1170 u24 24)⟩,⟨Z1936,Z5141,Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z5735,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3647,(R Z6803 u68 68),(R Z271 u8 8)⟩,⟨Z1383,(R Z4627 u103 103),(R Z7742 u104 104),Z1383⟩,⟨Z2187,Z5306,Z2187,Z2187⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z5962 u68 68),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3866,(R Z6962 u70 70),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z4934 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2293,Z5449,Z2293,Z2293⟩,⟨Z3031,Z6182,Z3031,Z3031⟩⟩,⟨⟨Z957,(R Z4224 u103 103),Z7248,Z957⟩,⟨Z1734,(R Z5005 u12 12),Z1734,Z1734⟩,⟨(R (R Z2482 u104 104) u128 128),Z5607,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3208 u128 128),Z6434,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z6682,(R u65 Z29 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4518,Z7583,(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1983,Z5184,Z1983,Z1983⟩,⟨Z2678,(R Z5767 u103 103),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z3707,(R Z6835 u68 68),(R u65 Z446 65)⟩,⟨Z1409,Z4687,Z7783,Z1409⟩,⟨Z2224,Z5352,Z2224,Z2224⟩,⟨Z2946,(R Z6002 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),(R Z4074 u12 12),(R Z7059 u71 71),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),(R Z4952 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z5496,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,Z6224,Z3052,Z3052⟩⟩,⟨⟨Z991,Z4276,Z7313,Z991⟩,⟨Z1787,(R Z5026 u12 12),Z1787,Z1787⟩,⟨(R u113 Z2512 113),Z5653,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6516,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,(R (R Z6735 u68 68) u71 71),(R u65 Z69 65)⟩,⟨Z1321,Z4544,Z7618,Z1321⟩,⟨(R u56 Z2042 56),Z5236,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2749 56),Z5808,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z511,Z3735,(R (R Z6856 u68 68) u104 104),Z511⟩,⟨(R Z1438 u12 12),Z4727,Z7844,(R Z1438 u12 12)⟩,⟨Z2244,Z5376,Z2244,Z2244⟩,⟨Z2984,(R Z6060 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4104 u12 12),(R Z7128 u71 71),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1557 29),(R Z4969 u12 12),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z5535,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3070 64),Z6274,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1024,Z4351,Z7378,Z1024⟩,⟨Z1823,(R Z5045 u12 12),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z5691,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,Z6556,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R Z6760 u68 68),(R u65 Z129 65)⟩,⟨Z1350,(R Z4589 u103 103),(R Z7707 u104 104),Z1350⟩,⟨Z2156,Z5265,Z2156,Z2156⟩,⟨(R u56 Z2790 56),Z5844,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z561,Z3800,(R (R Z6887 u70 70) u71 71),Z561⟩,⟨Z1462,(R Z4916 u12 12),Z1462,Z1462⟩,⟨Z2275,(R Z5396 u103 103),Z2275,Z2275⟩,⟨Z3006,(R Z6114 u71 71),Z3006,Z3006⟩⟩,⟨⟨Z906,Z4156,(R Z7159 u71 71),Z906⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4986 u12 12),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2393 45),Z5576,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3102,Z6386,Z3102,Z3102⟩⟩,⟨⟨Z1114,Z4435,Z7518,Z1114⟩,⟨Z1843,Z5083,Z1843,Z1843⟩,⟨(R u49 Z2577 49),Z5716,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3359,Z6594,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z6656,(R u1 Z9 1)⟩,⟨(R u88 Z1175 88),Z4488,Z7547,(R u88 Z1175 88)⟩,⟨Z1945,Z5146,Z1945,Z1945⟩,⟨Z2628,Z5740,Z2628,Z2628⟩⟩,⟨⟨Z316,Z3672,(R Z6811 u68 68),Z316⟩,⟨Z1390,Z4649,Z7749,Z1390⟩,⟨Z2198,Z5322,Z2198,Z2198⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z5974 u68 68),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3878,(R (R Z6993 u70 70) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z4939 u12 12),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),(R Z5456 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3035,Z6194,Z3035,Z3035⟩⟩,⟨⟨Z967,Z4235,Z7258,Z967⟩,⟨Z1750,(R Z5010 u12 12),Z1750,Z1750⟩,⟨(R u49 Z2494 49),Z5620,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3237,Z6442,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,Z6692,(R u65 Z34 65)⟩,⟨Z1254,(R Z4524 u103 103),Z7590,Z1254⟩,⟨Z1996,Z5195,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z5777,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3715,(R (R Z6840 u68 68) u104 104),(R Z483 u12 12)⟩,⟨Z1413,Z4698,(R Z7798 u104 104),Z1413⟩,⟨Z2231,Z5356,Z2231,Z2231⟩,⟨Z2965,(R Z6010 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4080 u12 12),(R Z7082 u71 71),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1527 93),(R Z4956 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z5502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3057 64),Z6242,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z998,Z4286,Z7344,Z998⟩,⟨Z1799,(R (R Z5030 u12 12) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z5658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3274 64),Z6524,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R (R (R Z6740 u68 68) u71 71) u104 104),Z88⟩,⟨Z1328,Z4551,Z7688,Z1328⟩,⟨Z2083,Z5244,Z2083,Z2083⟩,⟨Z2770,Z5815,Z2770,Z2770⟩⟩,⟨⟨Z531,Z3756,(R (R Z6860 u68 68) u104 104),Z531⟩,⟨Z1442,Z4732,Z1442,Z1442⟩,⟨Z2253,Z5381,Z2253,Z2253⟩,⟨Z2988,(R Z6078 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z826 80),(R Z4115 u12 12),(R (R Z7137 u71 71) u104 104),(R u80 Z826 80)⟩,⟨(R u29 Z1569 29),(R Z4973 u12 12),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5540,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3081,Z6284,Z3081,Z3081⟩⟩,⟨⟨(R u88 Z1033 88),Z4367,Z7492,(R u88 Z1033 88)⟩,⟨Z1827,(R Z5050 u12 12),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z5699,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3324,(R Z6571 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3617,(R Z6770 u68 68),(R (R Z163 u8 8) u12 12)⟩,⟨Z1356,Z4599,Z7715,Z1356⟩,⟨Z2161,Z5274,Z2161,Z2161⟩,⟨Z2803,Z5855,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z592 80),Z3842,(R (R Z6895 u70 70) u71 71),(R u80 Z592 80)⟩,⟨(R u29 Z1470 29),(R Z4921 u12 12),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,Z5405,Z2279,Z2279⟩,⟨Z3015,(R (R Z6140 u71 71) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z922,Z4165,Z7177,Z922⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4991 u12 12),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2409 109),Z5585,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6410,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1121 u24 24),Z4444,Z7524,(R Z1121 u24 24)⟩,⟨Z1858,Z5096,Z1858,Z1858⟩,⟨(R u49 Z2587 49),Z5720,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3378,(R Z6608 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z6664,(R u65 Z21 65)⟩,⟨(R u88 Z1183 88),Z4494,Z7553,(R u88 Z1183 88)⟩,⟨Z1956,Z5159,Z1956,Z1956⟩,⟨Z2652,Z5745,Z2652,Z2652⟩⟩,⟨⟨(R Z325 u8 8),Z3679,(R Z6815 u68 68),(R Z325 u8 8)⟩,⟨Z1395,Z4656,Z7761,Z1395⟩,⟨Z2209,Z5337,Z2209,Z2209⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z5986 u68 68),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4050 u12 12),(R Z7005 u70 70),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),(R Z4943 u12 12),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z5461,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,Z6208,Z3043,Z3043⟩⟩,⟨⟨Z979,Z4254,Z7272,Z979⟩,⟨Z1757,(R Z5016 u12 12),Z1757,Z1757⟩,⟨(R u49 Z2502 49),Z5633,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3259 u128 128),Z6498,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3509,(R (R (R Z6713 u68 68) u70 70) u71 71),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),Z4530,Z7599,(R u93 Z1292 93)⟩,⟨Z2002,Z5205,Z2002,Z2002⟩,⟨(R u113 Z2719 113),Z5786,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z3721,(R Z6845 u68 68),Z499⟩,⟨Z1418,Z4703,(R Z7804 u104 104),Z1418⟩,⟨Z2236,Z5364,Z2236,Z2236⟩,⟨Z2970,(R Z6018 u68 68),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z809 80),(R Z4087 u12 12),(R Z7089 u71 71),(R u80 Z809 80)⟩,⟨(R u93 Z1534 93),(R Z4960 u12 12),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z5521,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3061,Z6254,Z3061,Z3061⟩⟩,⟨⟨Z1005,Z4296,Z7349,Z1005⟩,⟨(R Z1814 u103 103),(R (R Z5035 u12 12) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z5670,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6540 u104 104),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R (R Z6745 u68 68) u71 71),(R u1 Z92 1)⟩,⟨Z1336,(R Z4560 u103 103),Z7693,Z1336⟩,⟨(R u109 Z2121 109),Z5255,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,(R Z5825 u103 103),Z2780,Z2780⟩⟩,⟨⟨Z541,Z3763,(R Z6865 u68 68),Z541⟩,⟨Z1449,(R Z4907 u12 12),Z1449,Z1449⟩,⟨(R Z2267 u12 12),Z5385,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2993,(R Z6088 u70 70),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4126,(R Z7141 u71 71),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R Z4978 u12 12),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z5550,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3088,Z6358,Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1070 93),Z4403,Z7496,(R u93 Z1070 93)⟩,⟨Z1831,Z5062,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z5706,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,Z6578,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3633,(R Z6795 u68 68),(R (R Z167 u8 8) u12 12)⟩,⟨Z1360,Z4615,Z7728,Z1360⟩,⟨Z2177,Z5283,Z2177,Z2177⟩,⟨Z2831,Z5866,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z598 80),Z3849,(R Z6908 u70 70),(R u80 Z598 80)⟩,⟨(R u29 Z1483 29),(R Z4925 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2284,Z5411,Z2284,Z2284⟩,⟨Z3022,(R Z6150 u71 71),Z3022,Z3022⟩⟩,⟨⟨Z926,Z4184,(R Z7207 u104 104),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4996 u12 12),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),Z5598,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6418 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1134 88),Z4451,(R Z7531 u104 104),(R u88 Z1134 88)⟩,⟨(R Z1868 u68 68),Z5116,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2591 49),(R Z5725 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3385,(R Z6620 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z6676,(R u65 Z25 65)⟩,⟨(R u88 Z1229 88),Z4507,Z7579,(R u88 Z1229 88)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5166 u103 103),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2674,Z5752,Z2674,Z2674⟩⟩,⟨⟨Z429,Z3689,(R (R Z6831 u68 68) u104 104),Z429⟩,⟨Z1403,Z4674,(R Z7771 u104 104),Z1403⟩,⟨Z2215,(R Z5344 u103 103),Z2215,Z2215⟩,⟨(R u113 Z2928 113),(R Z5994 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R Z4058 u12 12),(R Z7029 u70 70),Z724⟩,⟨(R u29 Z1503 29),(R Z4947 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z5476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3048,Z6216,Z3048,Z3048⟩⟩,⟨⟨Z985,Z4264,Z7285,Z985⟩,⟨Z1762,(R (R Z5021 u12 12) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2508 113),Z5644,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3265 64),Z6508,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R (R (R Z6723 u68 68) u70 70) u104 104),(R u1 Z42 1)⟩,⟨Z1307,Z4535,(R Z7607 u104 104),Z1307⟩,⟨Z2035,Z5219,Z2035,Z2035⟩,⟨(R u56 Z2736 56),(R Z5795 u103 103),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z507,Z3729,(R Z6851 u68 68),Z507⟩,⟨Z1426,Z4708,Z7820,Z1426⟩,⟨Z2240,Z5372,Z2240,Z2240⟩,⟨Z2976,(R Z6036 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4095 u12 12),(R Z7101 u71 71),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1553,(R Z4965 u12 12),Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z5531,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3066,Z6266,Z3066,Z3066⟩⟩,⟨⟨(R u88 Z1016 88),Z4332,(R Z7370 u104 104),(R u88 Z1016 88)⟩,⟨Z1819,(R Z5040 u12 12),Z1819,Z1819⟩,⟨(R u49 Z2525 49),Z5679,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6548,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R Z6755 u68 68),(R u1 Z102 1)⟩,⟨Z1345,Z4572,Z7701,Z1345⟩,⟨Z2138,(R Z5260 u103 103),Z2138,Z2138⟩,⟨(R Z2784 u120 120),(R Z5830 u103 103),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z547,Z3774,(R Z6871 u68 68),Z547⟩,⟨Z1454,(R Z4912 u12 12),Z1454,Z1454⟩,⟨Z2271,(R Z5391 u103 103),Z2271,Z2271⟩,⟨Z2999,(R Z6102 u71 71),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4146,(R (R Z7148 u71 71) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),(R Z4982 u12 12),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),(R Z5561 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3098,(R Z6372 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1083 93),Z4424,(R Z7514 u104 104),(R u93 Z1083 93)⟩,⟨Z1835,Z5072,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z5711,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,Z6586,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z267,Z3641,(R Z6799 u68 68),Z267⟩,⟨Z1370,(R Z4622 u103 103),Z7736,Z1370⟩,⟨Z2183,Z5293,Z2183,Z2183⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z5954 u68 68) u70 70),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z607,Z3855,(R (R Z6951 u70 70) u104 104),Z607⟩,⟨(R u93 Z1487 93),(R (R Z4929 u12 12) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2288,Z5432,Z2288,Z2288⟩,⟨Z3026,(R Z6162 u71 71),Z3026,Z3026⟩⟩,⟨⟨Z933,Z4211,Z7239,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5001 u12 12),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2452 64),Z5602,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3201,Z6426,Z3201,Z3201⟩⟩,⟨⟨Z1160,Z4467,Z7537,Z1160⟩,⟨(R u109 Z1905 109),Z5133,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),(R Z5730 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,Z6634,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z6644,(R u1 Z4 1)⟩,⟨(R Z1171 u24 24),(R Z4482 u103 103),(R Z7543 u104 104),(R Z1171 u24 24)⟩,⟨Z1937,Z5142,Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z5736,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3649,(R Z6807 u68 68),(R Z273 u8 8)⟩,⟨Z1384,(R Z4631 u103 103),(R Z7743 u104 104),Z1384⟩,⟨Z2188,Z5314,Z2188,Z2188⟩,⟨(R u56 Z2843 56),(R Z5964 u68 68),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3868,(R (R Z6963 u70 70) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z4935 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2294,Z5451,Z2294,Z2294⟩,⟨Z3032,Z6184,Z3032,Z3032⟩⟩,⟨⟨Z959,Z4229,(R Z7249 u104 104),Z959⟩,⟨Z1735,(R Z5006 u12 12),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z5612,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z6436,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z6683,(R u65 Z30 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4519,Z7585,(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1984,Z5185,Z1984,Z1984⟩,⟨(R Z2679 u120 120),Z5769,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z459,Z3708,(R Z6836 u68 68),Z459⟩,⟨Z1410,Z4688,Z7784,Z1410⟩,⟨Z2225,Z5353,Z2225,Z2225⟩,⟨Z2953,(R Z6004 u68 68),Z2953,Z2953⟩⟩,⟨⟨Z750,(R Z4075 u12 12),(R (R Z7060 u71 71) u104 104),Z750⟩,⟨(R u29 Z1508 29),(R Z4953 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z5497,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,Z6226,Z3054,Z3054⟩⟩,⟨⟨Z992,Z4277,Z7318,Z992⟩,⟨Z1788,(R Z5027 u12 12),Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z5654,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3270 64),Z6518,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,(R (R Z6737 u68 68) u71 71),(R u65 Z70 65)⟩,⟨Z1322,Z4546,Z7619,Z1322⟩,⟨(R u56 Z2044 56),(R Z5239 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2750 56),Z5809,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z512,Z3737,(R (R Z6857 u68 68) u104 104),Z512⟩,⟨(R Z1439 u12 12),Z4728,Z7846,(R Z1439 u12 12)⟩,⟨Z2245,Z5377,Z2245,Z2245⟩,⟨Z2985,(R Z6062 u70 70),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4110 u12 12),(R (R Z7129 u71 71) u104 104),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u29 Z1564 29),(R Z4970 u12 12),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z5536,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3071 64),Z6276,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u88 Z1026 88),Z4352,Z7379,(R u88 Z1026 88)⟩,⟨Z1824,(R Z5046 u12 12),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z5695,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,Z6558,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z6762 u68 68),(R u65 Z130 65)⟩,⟨Z1353,(R Z4591 u103 103),(R Z7709 u104 104),Z1353⟩,⟨Z2157,Z5266,Z2157,Z2157⟩,⟨(R u56 Z2795 56),Z5845,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z562,Z3821,(R (R Z6888 u70 70) u71 71),Z562⟩,⟨Z1463,(R Z4918 u12 12),Z1463,Z1463⟩,⟨Z2276,Z5398,Z2276,Z2276⟩,⟨Z3009,(R Z6126 u71 71),Z3009,Z3009⟩⟩,⟨⟨Z907,(R Z4158 u103 103),(R Z7161 u71 71),Z907⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4988 u12 12),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2395 45),Z5578,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3103 u128 128),Z6394,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4438 u103 103),Z7519,(R Z1117 u24 24)⟩,⟨Z1846,Z5086,Z1846,Z1846⟩,⟨(R u49 Z2578 49),(R Z5717 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3372,Z6596,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3455,Z6658,(R u1 Z11 1)⟩,⟨(R u88 Z1178 88),Z4490,Z7549,(R u88 Z1178 88)⟩,⟨Z1946,Z5147,Z1946,Z1946⟩,⟨(R u56 Z2645 56),Z5741,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z320,Z3674,(R Z6812 u68 68),Z320⟩,⟨Z1391,Z4651,Z7750,Z1391⟩,⟨Z2199,Z5325,Z2199,Z2199⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z5976 u68 68),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3880,(R Z6996 u70 70),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z4940 u12 12),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z5457,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,Z6200,Z3037,Z3037⟩⟩,⟨⟨Z968,Z4236,Z7259,Z968⟩,⟨Z1751,(R Z5011 u12 12),Z1751,Z1751⟩,⟨(R u49 Z2496 49),(R Z5626 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3254,Z6444,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z6694,Z35⟩,⟨(R u29 Z1255 29),Z4526,Z7592,(R u29 Z1255 29)⟩,⟨Z1998,Z5196,Z1998,Z1998⟩,⟨(R u113 Z2708 113),Z5780,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,Z3716,(R Z6841 u68 68),Z488⟩,⟨Z1414,Z4699,(R Z7799 u104 104),Z1414⟩,⟨Z2232,Z5358,Z2232,Z2232⟩,⟨Z2967,(R Z6012 u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u80 Z806 80),(R Z4081 u12 12),(R Z7084 u71 71),(R u80 Z806 80)⟩,⟨(R u93 Z1530 93),(R Z4957 u12 12),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z5508,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3058 64),Z6244,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z999,Z4288,(R Z7345 u104 104),Z999⟩,⟨Z1800,(R (R Z5031 u12 12) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z5660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6526,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R (R Z6741 u68 68) u71 71),(R u1 Z89 1)⟩,⟨Z1330,Z4552,(R Z7689 u104 104),Z1330⟩,⟨(R u45 Z2084 45),Z5247,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,Z5816,Z2777,Z2777⟩⟩,⟨⟨(R Z533 u12 12),Z3758,(R (R Z6861 u68 68) u104 104),(R Z533 u12 12)⟩,⟨Z1443,(R Z4904 u12 12),Z1443,Z1443⟩,⟨Z2254,(R Z5382 u103 103),Z2254,Z2254⟩,⟨Z2989,(R Z6080 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4118 u12 12),(R Z7138 u71 71),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z4974 u12 12),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z5541,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3082,Z6286,Z3082,Z3082⟩⟩,⟨⟨(R Z1039 u68 68),Z4376,(R Z7493 u104 104),(R Z1039 u68 68)⟩,⟨Z1828,(R Z5054 u12 12),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z5700,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3326,(R Z6572 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3618,(R Z6773 u68 68),(R Z164 u8 8)⟩,⟨Z1357,Z4603,Z7718,Z1357⟩,⟨Z2164,Z5275,Z2164,Z2164⟩,⟨Z2807,Z5856,Z2807,Z2807⟩⟩,⟨⟨Z594,Z3843,(R (R Z6897 u70 70) u71 71),Z594⟩,⟨(R u29 Z1473 29),(R Z4922 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2280,Z5406,Z2280,Z2280⟩,⟨Z3018,(R Z6142 u71 71),Z3018,Z3018⟩⟩,⟨⟨Z923,Z4168,(R Z7180 u104 104),Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4993 u12 12),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2411 109),Z5588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6412,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1122 88),Z4447,Z7526,(R u88 Z1122 88)⟩,⟨(R Z1865 u104 104),Z5097,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2588 49),Z5722,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3380,(R Z6610 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z6666,(R u65 Z22 65)⟩,⟨Z1187,Z4495,Z7558,Z1187⟩,⟨Z1967,Z5160,Z1967,Z1967⟩,⟨Z2662,Z5746,Z2662,Z2662⟩⟩,⟨⟨Z406,Z3680,(R Z6816 u68 68),Z406⟩,⟨Z1396,Z4663,Z7763,Z1396⟩,⟨Z2210,Z5339,Z2210,Z2210⟩,⟨Z2893,(R Z5988 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R Z694 u16 16),(R Z4051 u12 12),(R (R Z7009 u70 70) u104 104),(R Z694 u16 16)⟩,⟨Z1500,(R (R Z4944 u12 12) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z5462,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,Z6210,Z3044,Z3044⟩⟩,⟨⟨Z980,Z4258,Z7273,Z980⟩,⟨Z1759,(R Z5018 u12 12),Z1759,Z1759⟩,⟨(R u49 Z2505 49),Z5636,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u128 128),Z6500,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R (R Z6717 u68 68) u70 70),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),Z4531,Z7601,(R u93 Z1293 93)⟩,⟨Z2003,Z5207,Z2003,Z2003⟩,⟨(R u113 Z2720 113),Z5788,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z3724,(R (R Z6848 u68 68) u104 104),Z500⟩,⟨Z1420,Z4704,(R Z7805 u104 104),Z1420⟩,⟨Z2237,(R Z5365 u103 103),Z2237,Z2237⟩,⟨Z2972,(R Z6022 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z4090 u12 12) u103 103),(R Z7091 u71 71),(R u80 Z810 80)⟩,⟨(R u93 Z1535 93),(R Z4961 u12 12),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z5523,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3062,Z6256,Z3062,Z3062⟩⟩,⟨⟨Z1009,Z4302,Z7350,Z1009⟩,⟨Z1815,(R Z5036 u12 12),Z1815,Z1815⟩,⟨Z2522,Z5671,Z2522,Z2522⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6542,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,(R (R Z6746 u68 68) u71 71),(R u1 Z99 1)⟩,⟨Z1341,Z4564,Z7694,Z1341⟩,⟨(R u109 Z2122 109),Z5256,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2781 u120 120),(R Z5826 u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z542,Z3765,(R Z6866 u68 68),Z542⟩,⟨Z1451,(R Z4908 u12 12),Z1451,Z1451⟩,⟨(R Z2268 u12 12),Z5387,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2994,(R Z6090 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4128,(R Z7143 u71 71),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z4979 u12 12),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),(R Z5551 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3092,Z6366,Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1076 93),Z4411,Z7497,(R u93 Z1076 93)⟩,⟨Z1832,Z5067,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z5707,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3635,(R Z6796 u68 68),(R u1 Z195 1)⟩,⟨Z1362,Z4616,(R Z7733 u104 104),Z1362⟩,⟨Z2178,(R Z5287 u103 103),Z2178,Z2178⟩,⟨(R (R Z2834 u103 103) u120 120),Z5867,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z601,Z3850,(R Z6946 u70 70),Z601⟩,⟨(R u93 Z1484 93),(R Z4926 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2285,Z5417,Z2285,Z2285⟩,⟨Z3023,(R Z6154 u71 71),Z3023,Z3023⟩⟩,⟨⟨Z927,Z4190,Z7209,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4997 u12 12),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z5599,Z2435,Z2435⟩,⟨Z3158,(R Z6420 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u88 Z1136 88),Z4452,Z7532,(R u88 Z1136 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5122,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2602 113),(R Z5726 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3405,(R Z6624 u104 104),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z6678,(R u65 Z26 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4508,(R Z7580 u104 104),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5167 u103 103),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2675 u120 120),(R Z5753 u103 103),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3690,(R Z6832 u68 68),(R u65 Z434 65)⟩,⟨Z1406,Z4675,Z7776,Z1406⟩,⟨Z2217,Z5347,Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R Z5996 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z741,(R Z4067 u12 12),(R Z7042 u71 71),Z741⟩,⟨(R u29 Z1504 29),(R Z4949 u12 12),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),(R Z5483 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,Z6218,Z3049,Z3049⟩⟩,⟨⟨Z986,Z4266,Z7288,Z986⟩,⟨Z1763,(R Z5022 u12 12),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z5645,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6510,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R (R Z6725 u68 68) u70 70),(R u1 Z43 1)⟩,⟨Z1311,Z4536,(R Z7608 u104 104),Z1311⟩,⟨(R u56 Z2036 56),Z5221,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2742,Z5797,Z2742,Z2742⟩⟩,⟨⟨Z508,Z3730,(R Z6852 u68 68),Z508⟩,⟨Z1428,Z4723,Z7824,Z1428⟩,⟨Z2241,Z5373,Z2241,Z2241⟩,⟨Z2978,(R Z6046 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z815 80),(R Z4098 u12 12),(R Z7103 u71 71),(R u80 Z815 80)⟩,⟨(R u29 Z1554 29),(R Z4966 u12 12),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z5532,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,Z6268,Z3067,Z3067⟩⟩,⟨⟨Z1019,Z4336,(R Z7371 u104 104),Z1019⟩,⟨Z1820,(R Z5041 u12 12),Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R Z5681 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3283 64),Z6550,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R (R Z6756 u68 68) u104 104),(R u1 Z103 1)⟩,⟨Z1347,Z4580,Z7703,Z1347⟩,⟨Z2150,Z5261,Z2150,Z2150⟩,⟨Z2785,(R Z5831 u103 103),Z2785,Z2785⟩⟩,⟨⟨Z548,Z3793,(R Z6875 u68 68),Z548⟩,⟨Z1455,(R (R Z4913 u12 12) u103 103),Z1455,Z1455⟩,⟨Z2272,(R Z5392 u103 103),Z2272,Z2272⟩,⟨Z3000,(R Z6106 u71 71),Z3000,Z3000⟩⟩,⟨⟨Z883,Z4147,(R (R Z7150 u71 71) u104 104),Z883⟩,⟨Z1604,(R (R Z4983 u12 12) u103 103),Z1604,Z1604⟩,⟨(R u45 Z2384 45),(R Z5565 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3099 u128 128),Z6374,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1091,Z4426,Z7515,Z1091⟩,⟨Z1836,Z5077,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z5712,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3353,Z6588,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3642,(R Z6800 u68 68),(R Z268 u8 8)⟩,⟨Z1376,(R Z4623 u103 103),Z7738,Z1376⟩,⟨Z2184,Z5298,Z2184,Z2184⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5956 u68 68) u70 70),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z610 80),Z3856,(R Z6953 u70 70),(R u80 Z610 80)⟩,⟨(R u93 Z1488 93),(R Z4930 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2289,Z5437,Z2289,Z2289⟩,⟨Z3028,Z6170,Z3028,Z3028⟩⟩,⟨⟨Z934,Z4212,(R Z7240 u104 104),Z934⟩,⟨Z1712,(R Z5002 u12 12),Z1712,Z1712⟩,⟨(R Z2457 u16 16),Z5603,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3205 u128 128),Z6428,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1165,Z4470,(R Z7539 u104 104),Z1165⟩,⟨(R u109 Z1906 109),Z5138,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R Z5731 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3422,Z6636,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z6648,(R u1 Z5 1)⟩,⟨(R Z1172 u24 24),(R Z4483 u103 103),(R Z7544 u104 104),(R Z1172 u24 24)⟩,⟨Z1940,Z5143,Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z5737,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,Z3651,(R Z6809 u68 68),Z314⟩,⟨Z1385,(R Z4639 u103 103),(R Z7744 u104 104),Z1385⟩,⟨Z2189,Z5316,Z2189,Z2189⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z5966 u68 68),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3874,(R Z6965 u70 70),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z4936 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5454,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3033,Z6190,Z3033,Z3033⟩⟩,⟨⟨Z960,Z4231,Z7251,Z960⟩,⟨Z1736,(R Z5007 u12 12),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z5615,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3211,Z6438,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z6684,(R u65 Z31 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4522 u103 103),Z7586,(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1987,Z5186,Z1987,Z1987⟩,⟨(R Z2680 u120 120),Z5772,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z466,Z3710,(R Z6837 u68 68),Z466⟩,⟨Z1411,Z4689,Z7789,Z1411⟩,⟨Z2229,Z5354,Z2229,Z2229⟩,⟨Z2958,(R Z6006 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z756 80),(R Z4078 u12 12),(R Z7062 u71 71),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R Z4954 u12 12),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z5500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3055,Z6228,Z3055,Z3055⟩⟩,⟨⟨Z993,Z4280,Z7323,Z993⟩,⟨Z1789,(R Z5028 u12 12),Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R Z5655 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6520,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R (R Z6738 u68 68) u71 71),(R u65 Z71 65)⟩,⟨Z1323,Z4547,Z7625,Z1323⟩,⟨(R u56 Z2047 56),Z5241,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2768,Z5810,Z2768,Z2768⟩⟩,⟨⟨Z524,Z3738,(R (R Z6858 u68 68) u104 104),Z524⟩,⟨Z1440,Z4730,Z1440,Z1440⟩,⟨Z2247,Z5379,Z2247,Z2247⟩,⟨Z2986,(R Z6064 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4111 u12 12),(R Z7131 u71 71),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4971 u12 12) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z5537,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3072,Z6280,Z3072,Z3072⟩⟩,⟨⟨(R u88 Z1028 88),Z4359,Z7390,(R u88 Z1028 88)⟩,⟨Z1825,(R Z5048 u12 12),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z5696,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3320,Z6562,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3615,(R Z6766 u68 68),(R (R Z139 u68 68) u71 71)⟩,⟨Z1354,(R Z4592 u103 103),Z7713,Z1354⟩,⟨Z2158,Z5267,Z2158,Z2158⟩,⟨(R u56 Z2796 56),Z5846,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z563,Z3823,(R (R Z6892 u70 70) u71 71),Z563⟩,⟨Z1464,(R Z4919 u12 12),Z1464,Z1464⟩,⟨Z2277,Z5401,Z2277,Z2277⟩,⟨Z3011,(R Z6130 u71 71),Z3011,Z3011⟩⟩,⟨⟨Z908,(R Z4160 u103 103),(R Z7165 u71 71),Z908⟩,⟨(R u88 Z1643 88),(R Z4989 u12 12),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2397 45),Z5579,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3104 u128 128),Z6406,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4439 u103 103),Z7522,(R Z1118 u24 24)⟩,⟨Z1847,Z5087,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z5718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3373,(R Z6604 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z6660,(R u1 Z18 1)⟩,⟨(R u88 Z1179 88),Z4491,Z7550,(R u88 Z1179 88)⟩,⟨Z1948,(R Z5157 u103 103),Z1948,Z1948⟩,⟨(R u56 Z2646 56),Z5742,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3675,(R Z6813 u68 68),(R Z322 u8 8)⟩,⟨Z1393,Z4652,Z7751,Z1393⟩,⟨Z2205,Z5329,Z2205,Z2205⟩,⟨(R u56 Z2852 56),(R Z5978 u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3881,(R (R Z7001 u70 70) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z4941 u12 12),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z5458,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R Z6204 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z970,Z4243,(R Z7265 u104 104),Z970⟩,⟨Z1755,(R (R Z5013 u12 12) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2497 49),(R Z5627 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3255,Z6494,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z6696,(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),Z4527,Z7593,(R u93 Z1281 93)⟩,⟨Z1999,Z5197,Z1999,Z1999⟩,⟨(R u113 Z2713 113),Z5781,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,Z3718,(R Z6842 u68 68),Z489⟩,⟨Z1415,Z4700,(R Z7800 u104 104),Z1415⟩,⟨Z2233,Z5360,Z2233,Z2233⟩,⟨Z2968,(R Z6014 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z807 80),(R Z4082 u12 12),(R Z7086 u71 71),(R u80 Z807 80)⟩,⟨(R u93 Z1531 93),(R (R Z4958 u12 12) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z5510,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3059 64),Z6250,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1003,Z4292,Z7346,Z1003⟩,⟨(R Z1812 u103 103),(R (R Z5033 u12 12) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),Z5661,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3276 64),Z6528,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R Z6742 u68 68) u71 71),(R u1 Z90 1)⟩,⟨Z1332,Z4556,Z7690,Z1332⟩,⟨(R u109 Z2110 109),Z5252,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,(R Z5818 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R Z534 u12 12),Z3759,(R Z6863 u68 68),(R Z534 u12 12)⟩,⟨Z1446,(R Z4905 u12 12),Z1446,Z1446⟩,⟨Z2259,Z5383,Z2259,Z2259⟩,⟨Z2990,(R Z6082 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4119 u12 12),(R Z7139 u71 71),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z4976 u12 12),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),(R Z5543 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3086,Z6288,Z3086,Z3086⟩⟩,⟨⟨Z1042,Z4378,Z7494,Z1042⟩,⟨Z1829,(R Z5055 u12 12),Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z5701,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,Z6574,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3620,(R Z6774 u68 68),(R Z165 u12 12)⟩,⟨Z1358,Z4604,Z7724,Z1358⟩,⟨Z2171,Z5276,Z2171,Z2171⟩,⟨Z2813,Z5861,Z2813,Z2813⟩⟩,⟨⟨Z595,Z3847,(R Z6903 u70 70),Z595⟩,⟨(R u29 Z1474 29),(R Z4923 u12 12),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2282,Z5409,Z2282,Z2282⟩,⟨Z3020,(R Z6146 u71 71),Z3020,Z3020⟩⟩,⟨⟨Z924,Z4171,Z7204,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4994 u12 12) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),Z5592,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6414,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1125 88),Z4448,Z7527,(R u88 Z1125 88)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5104,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2589 49),Z5723,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3382,(R Z6612 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z6668,(R u65 Z23 65)⟩,⟨(R Z1200 u71 71),Z4496,Z7559,(R Z1200 u71 71)⟩,⟨(R Z1971 u104 104),Z5163,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2668,Z5750,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z408 1),Z3684,(R Z6829 u68 68),(R u1 Z408 1)⟩,⟨Z1400,Z4667,(R Z7769 u104 104),Z1400⟩,⟨Z2211,Z5342,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R Z5990 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4054 u12 12),(R (R Z7010 u70 70) u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4945 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z5463,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3046,Z6212,Z3046,Z3046⟩⟩,⟨⟨Z983,Z4260,Z7274,Z983⟩,⟨Z1760,(R Z5019 u12 12),Z1760,Z1760⟩,⟨(R u113 Z2506 113),Z5637,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3261 u128 128),(R Z6502 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R (R Z6718 u68 68) u70 70),(R u1 Z40 1)⟩,⟨(R u93 Z1299 93),Z4532,(R Z7605 u104 104),(R u93 Z1299 93)⟩,⟨Z2032,Z5211,Z2032,Z2032⟩,⟨Z2731,(R Z5791 u103 103),Z2731,Z2731⟩⟩,⟨⟨Z501,Z3725,(R Z6849 u68 68),Z501⟩,⟨Z1422,Z4706,(R Z7806 u104 104),Z1422⟩,⟨Z2238,Z5368,Z2238,Z2238⟩,⟨Z2973,(R Z6024 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4091 u12 12) u103 103),(R Z7098 u71 71),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1536 93),(R Z4963 u12 12),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z5527,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3063 64),Z6258,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z1011 u24 24),Z4326,Z7357,(R Z1011 u24 24)⟩,⟨(R Z1817 u103 103),(R Z5037 u12 12),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z5675,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3280 64),Z6544,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3586,(R Z6750 u68 68),(R u1 Z100 1)⟩,⟨Z1342,Z4568,Z7698,Z1342⟩,⟨Z2133,Z5258,Z2133,Z2133⟩,⟨(R Z2782 u120 120),(R Z5827 u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z543,Z3767,(R Z6869 u68 68),Z543⟩,⟨Z1452,(R Z4909 u12 12),Z1452,Z1452⟩,⟨Z2269,Z5388,Z2269,Z2269⟩,⟨Z2996,(R Z6092 u70 70),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4140,(R (R Z7145 u71 71) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R Z4980 u12 12),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),Z5554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3093,Z6368,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1077 93),Z4415,Z7512,(R u93 Z1077 93)⟩,⟨Z1833,Z5068,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z5708,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z6582,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3637,(R Z6797 u68 68),(R u1 Z200 1)⟩,⟨Z1368,Z4619,Z7734,Z1368⟩,⟨Z2180,(R Z5291 u103 103),Z2180,Z2180⟩,⟨(R Z2835 u120 120),Z5868,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z603 80),Z3852,(R Z6949 u70 70),(R u80 Z603 80)⟩,⟨(R u93 Z1485 93),(R Z4927 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2286,Z5420,Z2286,Z2286⟩,⟨Z3024,(R Z6156 u71 71),Z3024,Z3024⟩⟩,⟨⟨Z931,Z4209,Z7210,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4999 u12 12),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2441 64),(R Z5600 u103 103),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3169 64),Z6422,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z1146 u70 70),Z4459,Z7533,(R Z1146 u70 70)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5127,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2603 113),(R Z5727 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,Z6630,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z6680,(R u65 Z27 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4515,Z7581,(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z1975 u70 70),Z5175,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2676 u120 120),(R Z5762 u103 103),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R Z6833 u68 68),(R u65 Z440 65)⟩,⟨Z1407,Z4676,Z7777,Z1407⟩,⟨Z2218,Z5350,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4070 u12 12),(R Z7047 u71 71),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R Z4950 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z5489,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3050,Z6220,Z3050,Z3050⟩⟩,⟨⟨Z988,Z4270,Z7311,Z988⟩,⟨Z1765,(R Z5023 u12 12),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z5646,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3267 64),Z6512,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R (R Z6731 u68 68) u71 71),(R u1 Z44 1)⟩,⟨Z1316,Z4542,Z7612,Z1316⟩,⟨(R u56 Z2038 56),Z5224,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2743,Z5800,Z2743,Z2743⟩⟩,⟨⟨Z509,Z3732,(R Z6853 u68 68),Z509⟩,⟨Z1431,Z4724,Z7825,Z1431⟩,⟨Z2242,(R Z5374 u103 103),Z2242,Z2242⟩,⟨Z2979,(R Z6052 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z816 80),(R Z4099 u12 12),(R Z7105 u71 71),(R u80 Z816 80)⟩,⟨(R u29 Z1555 29),(R Z4967 u12 12),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z5533,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3068,Z6270,Z3068,Z3068⟩⟩,⟨⟨(R u88 Z1020 88),Z4345,(R Z7372 u104 104),(R u88 Z1020 88)⟩,⟨Z1821,(R Z5042 u12 12),Z1821,Z1821⟩,⟨(R u49 Z2527 49),(R Z5682 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6552,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R Z6757 u68 68),(R u1 Z104 1)⟩,⟨Z1348,Z4583,(R Z7705 u104 104),Z1348⟩,⟨Z2151,Z5262,Z2151,Z2151⟩,⟨(R Z2786 u120 120),Z5838,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z559,Z3794,(R Z6876 u68 68),Z559⟩,⟨Z1459,(R Z4914 u12 12),Z1459,Z1459⟩,⟨Z2273,(R Z5394 u103 103),Z2273,Z2273⟩,⟨Z3002,(R Z6107 u71 71),Z3002,Z3002⟩⟩,⟨⟨Z894,Z4152,(R Z7152 u71 71),Z894⟩,⟨Z1606,(R Z4984 u12 12),Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z5567,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3100 u128 128),Z6378,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1095,Z4427,Z7516,Z1095⟩,⟨Z1837,Z5079,Z1837,Z1837⟩,⟨Z2575,Z5714,Z2575,Z2575⟩,⟨Z3355,Z6590,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3644,(R Z6801 u68 68),(R Z269 u8 8)⟩,⟨Z1380,(R Z4624 u103 103),Z7739,Z1380⟩,⟨Z2185,Z5304,Z2185,Z2185⟩,⟨(R Z2839 u103 103),(R (R Z5958 u68 68) u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z615 u68 68),Z3857,(R Z6954 u70 70),(R Z615 u68 68)⟩,⟨(R u93 Z1489 93),(R Z4931 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2291,Z5438,Z2291,Z2291⟩,⟨Z3029,Z6172,Z3029,Z3029⟩⟩,⟨⟨Z936,(R Z4222 u103 103),Z7244,Z936⟩,⟨Z1723,(R Z5003 u12 12),Z1723,Z1723⟩,⟨(R u80 Z2468 80),Z5605,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3206 u128 128),Z6430,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1167,Z4471,(R Z7540 u104 104),Z1167⟩,⟨(R Z1920 u103 103),Z5139,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z5732,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3424,Z6638,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z6654,(R u1 Z8 1)⟩,⟨(R Z1173 u24 24),(R Z4484 u103 103),Z7546,(R Z1173 u24 24)⟩,⟨Z1943,Z5145,Z1943,Z1943⟩,⟨Z2626,Z5738,Z2626,Z2626⟩⟩,⟨⟨Z315,Z3656,(R (R Z6810 u68 68) u104 104),Z315⟩,⟨Z1388,(R Z4643 u103 103),Z7748,Z1388⟩,⟨Z2197,(R Z5319 u103 103),Z2197,Z2197⟩,⟨(R u56 Z2846 56),(R Z5968 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3875,(R Z6985 u70 70),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z4937 u12 12),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5455,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3034,Z6192,Z3034,Z3034⟩⟩,⟨⟨Z962,Z4234,(R Z7257 u104 104),Z962⟩,⟨Z1749,(R Z5009 u12 12),Z1749,Z1749⟩,⟨(R u49 Z2493 49),Z5616,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3216 64),Z6440,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z6690,(R u65 Z32 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4523 u103 103),Z7588,(R (R u88 Z1249 88) u120 120)⟩,⟨Z1990,Z5192,Z1990,Z1990⟩,⟨Z2681,Z5776,Z2681,Z2681⟩⟩,⟨⟨Z478,Z3712,(R Z6839 u68 68),Z478⟩,⟨Z1412,Z4691,(R Z7797 u104 104),Z1412⟩,⟨Z2230,(R Z5355 u103 103),Z2230,Z2230⟩,⟨Z2962,(R Z6008 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z776 u71 71),(R Z4079 u12 12),(R Z7064 u71 71),(R Z776 u71 71)⟩,⟨(R u29 Z1510 29),(R Z4955 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z5501,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3056,Z6238,Z3056,Z3056⟩⟩,⟨⟨Z997,(R Z4282 u103 103),Z7343,Z997⟩,⟨Z1791,(R (R Z5029 u12 12) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z5657,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6522,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3566,(R (R Z6739 u68 68) u71 71),(R (R Z87 u68 68) u70 70)⟩,⟨Z1327,Z4550,Z7628,Z1327⟩,⟨(R Z2052 u8 8),Z5242,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2769,Z5814,Z2769,Z2769⟩⟩,⟨⟨Z525,Z3741,(R (R Z6859 u68 68) u104 104),Z525⟩,⟨Z1441,Z4731,Z1441,Z1441⟩,⟨Z2248,Z5380,Z2248,Z2248⟩,⟨Z2987,(R (R Z6072 u70 70) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4114 u12 12),(R Z7133 u71 71),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1567 29),(R Z4972 u12 12),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z5539,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,Z6282,Z3080,Z3080⟩⟩,⟨⟨Z1030,Z4364,Z7490,Z1030⟩,⟨Z1826,(R Z5049 u12 12),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z5697,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,Z6564,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3616,(R Z6768 u68 68),(R (R Z162 u8 8) u12 12)⟩,⟨Z1355,Z4595,Z7714,Z1355⟩,⟨Z2159,(R Z5269 u103 103),Z2159,Z2159⟩,⟨(R u56 Z2797 56),Z5854,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z564,Z3830,(R (R (R Z6893 u70 70) u71 71) u104 104),Z564⟩,⟨Z1465,(R Z4920 u12 12),Z1465,Z1465⟩,⟨Z2278,Z5403,Z2278,Z2278⟩,⟨Z3012,(R Z6132 u71 71),Z3012,Z3012⟩⟩,⟨⟨Z920,Z4164,(R Z7168 u71 71),Z920⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4990 u12 12),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2398 45),Z5580,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6408,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4440 u103 103),(R Z7523 u104 104),(R Z1119 u24 24)⟩,⟨Z1852,Z5091,Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z5719,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3375,(R Z6606 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z6662,(R u65 Z19 65)⟩,⟨(R u88 Z1181 88),Z4492,Z7552,(R u88 Z1181 88)⟩,⟨Z1949,Z5158,Z1949,Z1949⟩,⟨(R u56 Z2647 56),Z5744,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3677,(R Z6814 u68 68),(R Z323 u8 8)⟩,⟨Z1394,Z4655,Z7760,Z1394⟩,⟨Z2208,Z5334,Z2208,Z2208⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z5980 u68 68),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z671,Z3882,(R Z7003 u70 70),Z671⟩,⟨(R u93 Z1498 93),(R Z4942 u12 12),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z5459,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3042,Z6206,Z3042,Z3042⟩⟩,⟨⟨Z971,Z4251,(R Z7270 u104 104),Z971⟩,⟨Z1756,(R Z5015 u12 12),Z1756,Z1756⟩,⟨(R u49 Z2498 49),(R Z5631 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3258 u128 128),Z6496,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z6704,(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),Z4528,(R Z7597 u104 104),(R u93 Z1287 93)⟩,⟨Z2001,Z5202,Z2001,Z2001⟩,⟨(R u113 Z2714 113),Z5782,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z3719,(R Z6843 u68 68),Z497⟩,⟨Z1417,Z4702,(R Z7803 u104 104),Z1417⟩,⟨Z2235,Z5363,Z2235,Z2235⟩,⟨Z2969,(R Z6016 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4084 u12 12),(R (R Z7087 u71 71) u104 104),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u93 Z1533 93),(R Z4959 u12 12),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z5516,Z2329,Z2329⟩,⟨Z3060,Z6252,Z3060,Z3060⟩⟩,⟨⟨Z1004,Z4295,Z7347,Z1004⟩,⟨(R Z1813 u103 103),(R (R Z5034 u12 12) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),Z5662,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3277 64),Z6536,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R (R Z6744 u68 68) u71 71),(R u1 Z91 1)⟩,⟨Z1333,(R Z4559 u103 103),Z7692,Z1333⟩,⟨(R u109 Z2115 109),Z5253,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2779,(R Z5823 u103 103),Z2779,Z2779⟩⟩,⟨⟨(R Z536 u12 12),Z3761,(R Z6864 u68 68),(R Z536 u12 12)⟩,⟨Z1448,(R Z4906 u12 12),Z1448,Z1448⟩,⟨(R Z2266 u12 12),Z5384,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2991,(R Z6084 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4120 u12 12),(R Z7140 u71 71),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R Z4977 u12 12),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),Z5548,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3087,Z6350,Z3087,Z3087⟩⟩,⟨⟨(R u29 Z1044 29),Z4379,Z7495,(R u29 Z1044 29)⟩,⟨Z1830,(R Z5056 u12 12),Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z5705,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,Z6576,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3632,(R Z6793 u68 68),(R (R Z166 u8 8) u12 12)⟩,⟨Z1359,Z4611,Z7725,Z1359⟩,⟨Z2176,Z5280,Z2176,Z2176⟩,⟨Z2828,Z5862,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z597 80),Z3848,(R Z6904 u70 70),(R u80 Z597 80)⟩,⟨(R u29 Z1476 29),(R Z4924 u12 12),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2283,Z5410,Z2283,Z2283⟩,⟨Z3021,(R Z6148 u71 71),Z3021,Z3021⟩⟩,⟨⟨Z925,Z4172,Z7206,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4995 u12 12),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z5593,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6416,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1132 88),Z4450,Z7528,(R u88 Z1132 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5110,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2590 49),Z5724,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3384,(R Z6616 u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z6674,(R u65 Z24 65)⟩,⟨(R u88 Z1228 88),Z4503,Z7578,(R u88 Z1228 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5164,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2669,Z5751,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z415 1),Z3688,(R Z6830 u68 68),(R u1 Z415 1)⟩,⟨Z1402,Z4671,(R Z7770 u104 104),Z1402⟩,⟨Z2212,Z5343,Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R Z5992 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4055 u12 12),(R Z7023 u70 70),(R Z722 u70 70)⟩,⟨(R u29 Z1502 29),(R Z4946 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z5468,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,Z6214,Z3047,Z3047⟩⟩,⟨⟨Z984,Z4262,Z7279,Z984⟩,⟨Z1761,(R Z5020 u12 12),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z5638,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z6504 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R (R Z6722 u68 68) u70 70),(R u1 Z41 1)⟩,⟨Z1304,Z4534,(R Z7606 u104 104),Z1304⟩,⟨(R u56 Z2033 56),Z5217,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2734,(R Z5794 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z506,Z3726,(R Z6850 u68 68),Z506⟩,⟨Z1424,Z4707,(R Z7810 u104 104),Z1424⟩,⟨Z2239,Z5371,Z2239,Z2239⟩,⟨Z2975,(R Z6034 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4094 u12 12),(R (R Z7099 u71 71) u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1552,(R Z4964 u12 12),Z1552,Z1552⟩,⟨(R u45 Z2333 45),Z5530,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3065 64),Z6260,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4327,(R Z7362 u104 104),(R Z1015 u24 24)⟩,⟨Z1818,(R Z5039 u12 12),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z5678,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6546,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z6754 u68 68),(R u1 Z101 1)⟩,⟨Z1344,Z4570,Z7699,Z1344⟩,⟨Z2136,Z5259,Z2136,Z2136⟩,⟨(R Z2783 u120 120),(R Z5829 u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z546,Z3773,(R Z6870 u68 68),Z546⟩,⟨Z1453,(R Z4910 u12 12),Z1453,Z1453⟩,⟨Z2270,Z5389,Z2270,Z2270⟩,⟨Z2997,(R Z6094 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4144,(R (R Z7146 u71 71) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R Z4981 u12 12),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,(R Z5560 u103 103),Z2382,Z2382⟩,⟨Z3094,(R Z6370 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1082 93),Z4422,Z7513,(R u93 Z1082 93)⟩,⟨Z1834,Z5070,Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R Z5709 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,Z6584,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3639,(R (R Z6798 u68 68) u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1369,Z4620,Z7735,Z1369⟩,⟨Z2182,Z5292,Z2182,Z2182⟩,⟨(R (R Z2836 u103 103) u120 120),Z5872,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z604 80),Z3854,(R Z6950 u70 70),(R u80 Z604 80)⟩,⟨(R u93 Z1486 93),(R Z4928 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2287,Z5426,Z2287,Z2287⟩,⟨Z3025,(R Z6158 u71 71),Z3025,Z3025⟩⟩,⟨⟨Z932,Z4210,Z7211,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5000 u12 12),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2449 64),Z5601,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3183,Z6424,Z3183,Z3183⟩⟩,⟨⟨Z1148,Z4464,Z7535,Z1148⟩,⟨(R u45 Z1873 45),Z5132,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),(R Z5729 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,Z6632,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z6681,(R u65 Z28 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4516,Z7582,(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5178,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R Z2677 u120 120),(R Z5765 u103 103),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3696,(R Z6834 u68 68),(R u65 Z441 65)⟩,⟨Z1408,Z4683,Z7782,Z1408⟩,⟨Z2223,Z5351,Z2223,Z2223⟩,⟨Z2942,(R (R Z6000 u68 68) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),(R Z4071 u12 12),(R Z7054 u71 71),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4951 u12 12),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z5494,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,Z6222,Z3051,Z3051⟩⟩,⟨⟨Z989,Z4271,(R Z7312 u104 104),Z989⟩,⟨Z1770,(R Z5024 u12 12),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z5652,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3268 64),Z6514,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R (R Z6734 u68 68) u71 71),(R u1 Z45 1)⟩,⟨Z1318,Z4543,Z7613,Z1318⟩,⟨Z2041,Z5230,Z2041,Z2041⟩,⟨(R u56 Z2748 56),Z5802,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z510,Z3733,(R Z6854 u68 68),Z510⟩,⟨(R Z1437 u12 12),Z4726,Z7835,(R Z1437 u12 12)⟩,⟨Z2243,Z5375,Z2243,Z2243⟩,⟨Z2983,(R Z6058 u70 70),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4103 u12 12),(R Z7122 u71 71),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),(R Z4968 u12 12),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z5534 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3069 64),Z6272,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u88 Z1022 88),Z4347,Z7377,(R u88 Z1022 88)⟩,⟨Z1822,(R Z5044 u12 12),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z5688,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,Z6554,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z6758 u68 68),(R u65 Z128 65)⟩,⟨Z1349,Z4588,(R Z7706 u104 104),Z1349⟩,⟨Z2152,Z5263,Z2152,Z2152⟩,⟨Z2787,Z5842,Z2787,Z2787⟩⟩,⟨⟨Z560,Z3799,(R Z6878 u68 68),Z560⟩,⟨Z1460,(R Z4915 u12 12),Z1460,Z1460⟩,⟨Z2274,(R Z5395 u103 103),Z2274,Z2274⟩,⟨Z3005,(R Z6108 u71 71),Z3005,Z3005⟩⟩,⟨⟨Z904,Z4155,(R Z7154 u71 71),Z904⟩,⟨(R u64 Z1613 64),(R Z4985 u12 12),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2386 45),Z5572,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3101 u128 128),Z6382,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1101,Z4432,Z7517,Z1101⟩,⟨Z1838,(R Z5080 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z5715,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3357,Z6592,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3645,(R Z6802 u68 68),(R Z270 u8 8)⟩,⟨Z1381,(R Z4626 u103 103),(R Z7741 u104 104),Z1381⟩,⟨Z2186,Z5305,Z2186,Z2186⟩,⟨(R u56 Z2841 56),(R (R Z5960 u68 68) u71 71),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z618,Z3861,(R Z6955 u70 70),Z618⟩,⟨(R u93 Z1490 93),(R Z4932 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2292,Z5443,Z2292,Z2292⟩,⟨Z3030,Z6179,Z3030,Z3030⟩⟩,⟨⟨Z941,(R Z4223 u103 103),Z7246,Z941⟩,⟨Z1730,(R (R Z5004 u12 12) u103 103),Z1730,Z1730⟩,⟨(R u80 Z2474 80),Z5606,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3207 u128 128),Z6432,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z1169 u24 24),Z4472,(R Z7541 u104 104),(R Z1169 u24 24)⟩,⟨Z1924,(R Z5140 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z5733,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3427,Z6640,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32868 ok32868)
