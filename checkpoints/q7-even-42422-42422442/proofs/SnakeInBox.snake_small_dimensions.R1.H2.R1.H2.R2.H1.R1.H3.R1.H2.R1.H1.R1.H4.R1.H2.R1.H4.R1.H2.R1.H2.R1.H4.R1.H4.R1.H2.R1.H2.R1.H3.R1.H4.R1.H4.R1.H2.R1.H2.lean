import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s22574 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144014371850010678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825639465) (lf 1008918473160097832) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 1130534359494672422) (lf 1810635) (lf 1810635)) (node (lf 1040505) (lf 8707691956389057855526) (lf 1040505) (lf 1040505))) (node (node (lf 3557007381) (lf 139646433083459) (lf 3557007381) (lf 3557007381)) (node (lf 1663171) (lf 1117002666804314158) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 101158827966472) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 1843357) (lf 819740898383806492) (lf 1843357) (lf 1843357)) (node (lf 7181295691) (lf 117653516173376) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425608) (lf 1071984262045827080) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3228009)) (node (node (lf 7717953587) (lf 7822320294045380313118) (lf 7717953587) (lf 7717953587)) (node (lf 8117540287063797563540) (lf 138004547862536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775538359) (lf 8707601874500905631764) (lf 136905775538359) (lf 136905775538359)) (lf 900809546275553310))) (node (node (node (lf 872488965) (lf 123151745286179) (lf 872488965) (lf 872488965)) (node (lf 417835) (lf 1144037459110920232) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1130531062973005892) (lf 794717) (lf 794717)) (node (lf 3514795) (lf 8560181064089500958776) (lf 3514795) (lf 3514795))) (node (node (lf 3691241495) (lf 1144031961552699459) (lf 3691241495) (lf 3691241495)) (node (lf 8412670170696942895236) (lf 9150404814656219037748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1098959680723648520) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 125355399856260) (lf 1116978477548552220) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960038027460) (lf 9371864833728054919240) (lf 120960038027460) (lf 120960038027460)) (node (lf 13503584176538450182222) (lf 828753594659684364) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3219847)) (node (node (lf 134702591025317) (lf 8265105202209998159902) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 129752774836236) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957162926262) (lf 6789149499130388987926) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 109962102112296))) (node (node (node (lf 2617368583) (lf 109964249645128) (lf 2617368583) (lf 2617368583)) (node (lf 4362575901) (lf 139646432968748) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 127553751547984) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 8707836088069808390212) (lf 3391773) (lf 3391773))) (node (node (lf 5972877321) (lf 711654508266242076) (lf 5972877321) (lf 5972877321)) (node (lf 57729259987013) (lf 9371954894725486215220) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1071946878649925640) (lf 7047274567) (lf 7047274567)) (lf 3211601)) (node (node (lf 31338833174565) (lf 86865713922078) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523156041) (lf 9150539935839179931724) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 81369229328398) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 819740898585133084)) (node (node (lf 93694038668630720082395158) (lf 123151745138728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 1130494775867523092) (lf 5973401685) (lf 5973401685)) (node (lf 8121032761) (lf 8707610890496253411364) (lf 8121032761) (lf 8121032761)) (lf 123151745310764))) (node (node (node (lf 42334217805837) (lf 1008918477656555596) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309023) (lf 98960341893166) (lf 4228309023) (lf 4228309023)) (node (lf 6510288977) (lf 1099008061853302892) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 9076861052532334362712) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 85764994334748) (lf 1286173) (lf 1286173)) (node (lf 57729796874249) (lf 9150593966940080570422) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 891820483057057800) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 59926403915789) (lf 9371756724247253647390) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 9371954912317672259668) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1062940778772611086) (lf 2023543) (lf 2023543)) (lf 1008895937198424092)) (node (node (lf 9076653869361651925142) (lf 5235015720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 1130533258909286422) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 1044925280483409956) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 98966985769012)))) (node (node (node (node (lf 1335429) (lf 112155286855744) (lf 1335429) (lf 1335429)) (node (lf 66524816023593) (lf 117653516173352) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827019) (lf 1130512370469748792) (lf 1827019) (lf 1827019)) (node (lf 8523817025) (lf 8560262118987189125158) (lf 8523817025) (lf 8523817025))) (node (node (lf 46732801187861) (lf 1008922871206674499) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128261) (lf 1008918473160097838) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 127550328258568) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 417827) (lf 85767141982236) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 963886874261880896) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 81365202747404) (lf 15906726059) (lf 15906726059)) (lf 3244399)) (node (node (lf 16308953267) (lf 7822338308443889827870) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834291348) (lf 16844439564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775440087) (lf 7969822183543728963604) (lf 136905775440087) (lf 136905775440087)) (lf 963857187447791646))) (node (node (node (lf 2483134469) (lf 136350381572160) (lf 2483134469) (lf 2483134469)) (node (lf 1548467) (lf 123151745138732) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 1130537660042870852) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 1062950674377605176) (lf 3293449) (lf 3293449))) (node (node (lf 118208171532435) (lf 1117015865977405536) (lf 118208171532435) (lf 118208171532435)) (node (lf 98530627489893313900199942) (lf 954862082686713908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 882787994900283400) (lf 16443580645) (lf 16443580645)) (lf 3162439)) (node (node (lf 30239724216359) (lf 9150593952646429409308) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 7896161336625625464904) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654017663206) (lf 1062940778772611084) (lf 139654017663206) (lf 139654017663206)) (lf 3441021)) (node (node (lf 9002857885867424759972) (lf 9371954882630858309662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 85222083428366) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393833) (lf 7969822184643240591382) (lf 66528440393833) (lf 66528440393833)) (lf 117660831105064))) (node (node (node (lf 11208417415) (lf 963880282359513160) (lf 11208417415) (lf 11208417415)) (node (lf 499765) (lf 1008918473160097836) (lf 499765) (lf 499765)) (node (lf 6376054863) (lf 130852286480464) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 1044943972181082182) (lf 3522845) (lf 3522845))) (node (node (lf 5973155861) (lf 9371657643955939688476) (lf 5973155861) (lf 5973155861)) (node (lf 44535120453641) (lf 954863182198341686) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 972868784883023880) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 57728185999399) (lf 1116979577059901470) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396644407632502292552) (lf 9372062994310682837068) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121131061) (lf 828744798566531086) (lf 8121131061) (lf 8121131061)) (lf 900809546141335580)) (node (node (lf 93696104730989123407757334) (lf 918833285130780712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 85222083919892) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554745) (lf 828752496758816804) (lf 136905775554745) (lf 136905775554745)) (lf 4496818222))) (node (node (node (lf 43433863667727) (lf 1144026466477916236) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341855) (lf 1008906378532012078) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 1130538762238869612) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457325) (lf 9076870070726705397868) (lf 3457325) (lf 3457325))) (node (node (lf 12684861589) (lf 900805692213264412) (lf 12684861589) (lf 12684861589)) (node (lf 128106595147973) (lf 954873077803057216) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 1062957271447273480) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375457)) (node (node (lf 25841409253391) (lf 819741998834958366) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 9372063005305799114848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440148023) (lf 1044953867785797646) (lf 66528440148023) (lf 66528440148023)) (lf 1116978477548462108)) (node (node (lf 1515577) (lf 136347495432232) (lf 1515577) (lf 1515577)) (node (lf 136903762026697) (lf 137999715794980) (lf 136903762026697) (lf 136903762026697)) (node (lf 958573) (lf 1107975676206120996) (lf 958573) (lf 958573)) (lf 963869287243235380)))) (node (node (node (node (lf 1335431) (lf 5235040320) (lf 1335431) (lf 1335431)) (node (lf 12416630964) (lf 963886874261880872) (lf 12416630964) (lf 12416630964)) (node (lf 2056403) (lf 1130533261190987832) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 8781695105466144456742) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 1144030864524427348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747322053) (lf 1008923970718318638) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 738671705165299720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 1466531) (lf 1116978477548437532) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 1008923970718318656) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 738672804676943884) (lf 7315742765) (lf 7315742765)) (lf 3162487)) (node (node (lf 33538930286629) (lf 954849988058923038) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 107762541953036) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421687) (lf 882786896194338836) (lf 140204310421687) (lf 140204310421687)) (lf 1116982328389730334))) (node (node (node (lf 11074183301) (lf 139646432993344) (lf 11074183301) (lf 11074183301)) (node (lf 1564843) (lf 1008906378532012076) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130531063107223622) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 9076861034940148318264) (lf 3211535) (lf 3211535))) (node (node (lf 963857191810515078) (lf 1144050655733727352) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 118210990497927) (lf 1144013269854847028) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1071939182068416520) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 819741997224230942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806735) (lf 9371909869724328706120) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941737) (lf 1044942872669356044) (lf 1941737) (lf 1941737)) (lf 3359103)) (node (node (lf 9002857885867424645268) (lf 5234851880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 10402529294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295513) (lf 9002839852772854530070) (lf 66528440295513) (lf 66528440295513)) (lf 139648916504616))) (node (node (node (lf 2751537157) (lf 1117002666804314179) (lf 2751537157) (lf 2751537157)) (node (lf 12685058205) (lf 1008922871206674476) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 1130531064315183192) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695))) (node (node (lf 1261056277933637640) (lf 85766202261532) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 48933703852101) (lf 1144014369366474806) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 1098969576328445960) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 57727112224777) (lf 918821190502826014) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513262256791060552) (lf 1117010363385823310) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 134706483601589) (lf 828752495148040206) (lf 134706483601589) (lf 134706483601589)) (lf 918820090991370268)) (node (node (lf 135802102669479) (lf 100059853537320) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1062934734143586324) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 9002839860469435924516) (lf 136905641238745) (lf 136905641238745)) (lf 5235040302))) (node (node (node (lf 1543675923) (lf 116561319460942) (lf 1543675923) (lf 1543675923)) (node (lf 139650796011678) (lf 5235015726) (lf 139650796011678) (lf 139650796011678)) (node (lf 827427) (lf 101158827950088) (lf 827427) (lf 827427)) (lf 3440943)) (node (node (lf 10551960982613777399830) (lf 963856087935975452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118760746303684) (lf 1144024264971190336) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196222757367775272) (lf 118753162035208) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490145)) (node (node (lf 11142112669538808283150) (lf 900806791725056030) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400518164) (lf 137999849668616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 65427854778423) (lf 6789077440436839301140) (lf 65427854778423) (lf 65427854778423)) (lf 89620801241118)) (node (node (lf 35737953558569) (lf 954873077803057192) (lf 35737953558569) (lf 35737953558569)) (node (lf 1117012018962530504) (lf 1130504672680280102) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 8523800687) (lf 8707908128071660404772) (lf 8523800687) (lf 8523800687)) (lf 1144013272338382900)))) (node (node (node (node (lf 1335443) (lf 116561319460928) (lf 1335443) (lf 1335443)) (node (lf 16644513974) (lf 1008923970718318632) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956932425629850) (lf 1130512371275055172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 117111747289221) (lf 1144037459110920238) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 81369229328392) (lf 7047258181) (lf 7047258181)) (lf 3473729)) (node (node (lf 88255274378863047984037892) (lf 9150485866255372320796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 1144037459110920256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 882795691481792524) (lf 15906676941) (lf 15906676941)) (lf 3309943)) (node (node (lf 93091568025198314593337364) (lf 7896161313535881281566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 16844980236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968363734) (lf 8781695095570539806740) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1144021518340046878))) (node (node (node (lf 1006706695) (lf 918844280247222339) (lf 1006706695) (lf 1006706695)) (node (lf 2056347) (lf 116553870213164) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 1130534361642156102) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 972885277557784644) (lf 3424537) (lf 3424537))) (node (node (lf 1543675913) (lf 711654506118758428) (lf 1543675913) (lf 1543675913)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 90165322481672) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 126456052375714) (lf 963857187447570462) (lf 126456052375714) (lf 126456052375714)) (node (lf 100949364644900102929465414) (lf 963882476215320652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 1071975465952673804) (lf 16577896691) (lf 16577896691)) (lf 711654507528044572)) (node (node (lf 65424767508519) (lf 139646432804904) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 130852286480398) (lf 1777753) (lf 1777753)) (node (lf 8121131065) (lf 6789149506826970382372) (lf 8121131065) (lf 8121131065)) (lf 13086752812))) (node (node (node (lf 1006739467) (lf 112155421147171) (lf 1006739467) (lf 1006739467)) (node (lf 4362592303) (lf 1144031961552699436) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1130534363923857512) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 1108015258624950352) (lf 3227941) (lf 3227941))) (node (node (lf 1286299) (lf 963856087935942684) (lf 1286299) (lf 1286299)) (node (lf 48933166948361) (lf 9150485880549023481910) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 972878680487821320) (lf 16040911047) (lf 16040911047)) (lf 3539287)) (node (node (lf 10920940896786378424328) (lf 1116979577059917854) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16309199059) (lf 8265105231896812109908) (lf 16309199059) (lf 16309199059)) (node (lf 1117027414004498644) (lf 1062939679260966926) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 954852741669879836)) (node (node (lf 135802505322663) (lf 1008906378532012072) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 1130538756333289492) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531563521933528) (lf 891802891542118436) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 123151745310766))) (node (node (node (lf 1220629) (lf 123151745400899) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 136347495432238) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 81365202747400) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 999903581552459926) (lf 85766202310684) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127557845983428) (lf 1008918473160097856) (lf 127557845983428) (lf 127557845983428)) (node (lf 136904835915977) (lf 1062968266563715080) (lf 136904835915977) (lf 136904835915977)) (lf 3228003)) (node (node (lf 11142328850567594819598) (lf 963857187447767070) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771093) (lf 16844980232) (lf 134704738771093) (lf 134704738771093)) (node (lf 113038991888536552793096246) (lf 6125057704176870785044) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 86865713848350)) (node (node (lf 66524279136297) (lf 1144024264971190312) (lf 66524279136297) (lf 66524279136297)) (node (lf 679963) (lf 137999850012710) (lf 679963) (lf 679963)) (node (lf 1148555360443678910) (lf 9003074047650059616292) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 100060793167926))))) (node (node (node (node (node (lf 1106053) (lf 109955995164736) (lf 1106053) (lf 1106053)) (node (lf 66524279119913) (lf 1117004865827602472) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056413) (lf 1130537658029604902) (lf 2056413) (lf 2056413)) (node (lf 1040481) (lf 972868784883367974) (lf 1040481) (lf 1040481))) (node (node (lf 5704491029) (lf 139651063988302) (lf 5704491029) (lf 5704491029)) (node (lf 1728707) (lf 1144024264971190318) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 108856348885000) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 15033680028) (lf 7379517370382741323804) (lf 15033680028) (lf 15033680028)) (node (lf 15772262603) (lf 123151745400896) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1099005860212703240) (lf 1925227) (lf 1925227)) (lf 3260777)) (node (node (lf 12282405043) (lf 8265042151815214858270) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 138004682096648) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672231) (lf 6789149498030877360148) (lf 140204444672231) (lf 140204444672231)) (lf 900806791725080606))) (node (node (node (lf 1409359877) (lf 123156241842240) (lf 1409359877) (lf 1409359877)) (node (lf 417819) (lf 1144050653250650152) (lf 417819) (lf 417819)) (node (lf 6510321693) (lf 1062957274601717828) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 8707755016679445807160) (lf 3178761) (lf 3178761))) (node (node (lf 5838725143) (lf 1144031966183538774) (lf 5838725143) (lf 5838725143)) (node (lf 8412670172895966150788) (lf 900818886352961588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 738672804676943880) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 1026919682161262724) (lf 7896161312436369653788) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129756131049668) (lf 1008916274136858696) (lf 129756131049668) (lf 129756131049668)) (node (lf 13503516619794991923246) (lf 882796790993436684) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375485)) (node (node (lf 134702591025301) (lf 9150548917749667250206) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 138004547862540) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372058511608756486326) (lf 747680006884605974) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 109964249595944))) (node (node (node (lf 4764852231) (lf 954873083104755784) (lf 4764852231) (lf 4764852231)) (node (lf 532541) (lf 1008916274136809516) (lf 532541) (lf 532541)) (node (lf 6510338127) (lf 138004279394384) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 8781623064364780814404) (lf 3440925) (lf 3440925))) (node (node (lf 5973155863) (lf 7822131141761518780444) (lf 5973155863) (lf 5973155863)) (node (lf 40136939708425) (lf 900819985864589366) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1098968476816801800) (lf 7047274535) (lf 7047274535)) (lf 3244369)) (node (node (lf 22542605918217) (lf 954849988058644510) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412365) (lf 9371909871923351961676) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 1044916484389896206) (lf 2007157) (lf 2007157)) (lf 89620667170844)) (node (node (lf 93696104730989123407855654) (lf 136347495284776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1130504671472320532) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 8781397866791225835556) (lf 66527500640313) (lf 66527500640313)) (lf 123158389325868))) (node (node (node (lf 9887797112474035109892) (lf 1008918479804039244) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8523341879) (lf 1008905279020367918) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1130537662727225452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457321) (lf 9003083083436616695896) (lf 3457321) (lf 3457321))) (node (node (lf 10478164998020038606868) (lf 810733698323677212) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333745161) (lf 9371954895824997842998) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 107757508788232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139)) (node (node (lf 11068316684945203691532) (lf 819741997895434270) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440377431) (lf 1044936275599491086) (lf 66528440377431) (lf 66528440377431)) (lf 1008892084880957468)) (node (node (lf 9076626847213796245654) (lf 116553870213160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 747687700647411739) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 1062939679261327396) (lf 2089211) (lf 2089211)) (lf 107214463828020)))) (node (node (node (node (lf 1597573) (lf 112163272884288) (lf 1597573) (lf 1597573)) (node (lf 8120705081) (lf 123151745400872) (lf 8120705081) (lf 8120705081)) (node (lf 2056415) (lf 138001057972280) (lf 2056415) (lf 2056415)) (node (lf 991329) (lf 8707836071577133973542) (lf 991329) (lf 991329))) (node (node (lf 117110136348821) (lf 1008922877850550356) (lf 117110136348821) (lf 117110136348821)) (node (lf 97926090784102505085681668) (lf 123151745400878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 129749619949576) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 1351843) (lf 954848888547180572) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 1008922871206674496) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 118753161494540) (lf 16040943787) (lf 16040943787)) (lf 3285391)) (node (node (lf 8929043885775664726162) (lf 7896125284738862252062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 85222083428364) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 8560117993903508357140) (lf 136905775440055) (lf 136905775440055)) (lf 1008895937332641822))) (node (node (node (lf 4630618117) (lf 136347495456832) (lf 4630618117) (lf 4630618117)) (node (lf 1548459) (lf 98960341893164) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 1130538759554515012) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 8707836081472738623544) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532423) (lf 1144037461594194016) (lf 118208171532423) (lf 118208171532423)) (node (lf 98531217785703672605851654) (lf 963869282075672628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 82468740972552) (lf 15638241477) (lf 15638241477)) (lf 3211591)) (node (node (lf 25841275035655) (lf 9371954881531346681884) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535523139599) (lf 9371900862525073948744) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960233) (lf 972878680487821324) (lf 16040960233) (lf 16040960233)) (lf 3473789)) (node (node (lf 9002857885867424759956) (lf 9372062969021915398174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 138001863180302) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393817) (lf 8560117995003019984918) (lf 66528440393817) (lf 66528440393817)) (lf 123156241842216))) (node (node (node (lf 13355901063) (lf 963880277192015939) (lf 13355901063) (lf 13355901063)) (node (lf 4094009373) (lf 117653516173356) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 138004682096720) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 8560262136579375169606) (lf 3359007) (lf 3359007))) (node (node (lf 5973155849) (lf 85764994301980) (lf 5973155849) (lf 5973155849)) (node (lf 57730333745223) (lf 963870381587300406) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1044926379994693640) (lf 7986798631) (lf 7986798631)) (lf 3424597)) (node (node (lf 57727112241161) (lf 810734797835321374) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513254010252525640) (lf 963886874261880910) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852433461) (lf 891795194289242126) (lf 7852433461) (lf 7852433461)) (lf 900805692213452828)) (node (node (lf 101717107957927) (lf 954862082686615592) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 137998642053140) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456473) (lf 7969822192339821985828) (lf 136905775456473) (lf 136905775456473)) (lf 13086752814))) (node (node (node (lf 9961593097067773902854) (lf 1144026463994478659) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819292319) (lf 1116992771199516718) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877)) (node (lf 3506477) (lf 9076897092324469669996) (lf 3506477) (lf 3506477))) (node (node (lf 990895282651873428) (lf 918820090991181852) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 128107668906183) (lf 963880277192015936) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196222757368004648) (lf 108857020432392) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408225)) (node (node (lf 61026049810471) (lf 7822239229252087496734) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 16844423176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975260759) (lf 1062968266563715086) (lf 69826975260759) (lf 69826975260759)) (lf 1144003926019784732)) (node (node (lf 35737953558581) (lf 139646432968744) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930377) (lf 1062939679260966939) (lf 136904298930377) (lf 136904298930377)) (node (lf 893021) (lf 8560262117887677497380) (lf 893021) (lf 893021)) (lf 1008905279020490804)))) (node (node (node (node (lf 1597575) (lf 13086867520) (lf 1597575) (lf 1597575)) (node (lf 136351858475188) (lf 1008922871206674472) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728667) (lf 1130534360702631992) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 9003056034351061729318) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 1144030862041055299) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 125907840344261) (lf 1117010363385823278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 747678904554258440) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 1351717) (lf 1144000075715313692) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1117010363385823296) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 828744798566531084) (lf 7315693613) (lf 7315693613)) (lf 3211639)) (node (node (lf 31339638464533) (lf 963857187447881758) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 138001863180300) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 972858889278717972) (lf 140204310323415) (lf 140204310323415)) (lf 1116979577060089886))) (node (node (node (lf 13221666949) (lf 139651063988288) (lf 13221666949) (lf 13221666949)) (node (lf 1564827) (lf 109955995140140) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1062958374113345606) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 891820483728162884) (lf 3244303) (lf 3244303))) (node (node (lf 963870386419851410) (lf 1144050657881211000) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1035945575462789314) (lf 8265042163909842763828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 747687700647411720) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 88859811120682653817520134) (lf 86865713889310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 9150593976835685220424) (lf 43435743043599) (lf 43435743043599)) (node (lf 15973843176) (lf 1044943972181000204) (lf 15973843176) (lf 15973843176)) (lf 3383707)) (node (node (lf 1499191) (lf 116553870049320) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 16844980238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440295481) (lf 891795194960723990) (lf 66528440295481) (lf 66528440295481)) (lf 139651063988264))) (node (node (node (lf 4899282953) (lf 1117002671837872200) (lf 4899282953) (lf 4899282953)) (node (lf 12685050012) (lf 1117009263874179116) (lf 12685050012) (lf 12685050012)) (node (lf 8523603999) (lf 1062968269717995608) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 1044953867785797712) (lf 3490079) (lf 3490079))) (node (node (lf 1261056277933621256) (lf 918820090991149084) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 57729796874309) (lf 7822320307239519846454) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 882806686598234120) (lf 15638257863) (lf 15638257863)) (lf 3408215)) (node (node (lf 57728185999369) (lf 954849988058660894) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 1117015860944044110) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 90165322481678) (lf 136905641205973) (lf 136905641205973)) (lf 89620667285532)) (node (node (lf 135802102669463) (lf 918834384642424872) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 1130533258775068692) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238713) (lf 7305793448880598712356) (lf 136905641238713) (lf 136905641238713)) (lf 116553870237742))) (node (node (node (lf 82814444134824463330082835) (lf 117653516173347) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1441187619047702584) (lf 116553870213166) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 118753161478152) (lf 942183) (lf 942183)) (lf 3457327)) (node (node (lf 10551960982613777399822) (lf 1008892084880769052) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127556839325892) (lf 112155421147200) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196222757233557544) (lf 127550328799240) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3514795)) (node (node (lf 11142328850567594852390) (lf 918821190502973470) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 117112149942421) (lf 138001057775624) (lf 117112149942421) (lf 117112149942421)) (node (lf 113039213253971786519593046) (lf 675621313334919188) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 86865915265054)) (node (node (lf 4362543159) (lf 963880277192015912) (lf 4362543159) (lf 4362543159)) (node (lf 1117015867454570696) (lf 1130511269750145062) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800671) (lf 8781695104366632828964) (lf 8523800671) (lf 8523800671)) (lf 100066497396790)))) (node (node (node (node (lf 1597587) (lf 117658683621440) (lf 1597587) (lf 1597587)) (node (lf 16644513972) (lf 1117010363385823272) (lf 16644513972) (lf 16644513972)) (node (lf 1810525) (lf 107762542051396) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 7969876246530466807864) (lf 3326211) (lf 3326211))) (node (node (lf 2080563219) (lf 1117010366271782998) (lf 2080563219) (lf 2080563219)) (node (lf 8412670172896167502018) (lf 1144050653250650158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 972858889278226440) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 88255274414891845003001860) (lf 9371846795140289593372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886871749) (lf 1144050653250650176) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233612) (lf 90165322481676) (lf 130307833233612) (lf 130307833233612)) (lf 3342711)) (node (node (lf 93091568025198314593222676) (lf 8265096195010743402526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511405016791359471638) (lf 118757658394636) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372063017957968363702) (lf 9076861015148939018260) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 13086588968))) (node (node (node (lf 1543577607) (lf 918844288233209928) (lf 1543577607) (lf 1543577607)) (node (lf 9224227824150015983770) (lf 117653516058668) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1130537660177088582) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 1044942872669454404) (lf 3473689) (lf 3473689))) (node (node (lf 3825393685) (lf 6715326497336932417564) (lf 3825393685) (lf 3825393685)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 972867685371379720) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 126455045701766) (lf 1008893184392364062) (lf 126455045701766) (lf 126455045701766)) (node (lf 100948774286038799349235726) (lf 1008918473160114252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 1108015258624950284) (lf 16443662515) (lf 16443662515)) (lf 89620667023388)) (node (node (lf 30239992635415) (lf 4295344168) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 138004682096654) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 747687703466000420) (lf 66528306077785) (lf 66528306077785)) (lf 112163272884268))) (node (node (node (lf 5033287691) (lf 112163272900684) (lf 5033287691) (lf 5033287691)) (node (lf 4362592287) (lf 1117015860944044076) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130538761970434152) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 8707908156658962727000) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 1008892084880736284) (lf 1302683) (lf 1302683)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1044936275599491080) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 3154485291) (lf 1144001175226794014) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 9150548947436481200212) (lf 16309215443) (lf 16309215443)) (node (lf 1117027414004498612) (lf 828753594659684366) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 954848888547205148)) (node (node (lf 135801968320663) (lf 1116992771199516712) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764553) (lf 747680004065943574) (lf 119311441764553) (lf 119311441764553)) (node (lf 1121531563521933496) (lf 8560181053094384680996) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 123158389325870))) (node (node (node (lf 1946329107) (lf 123158389325902) (lf 1946329107) (lf 1946329107)) (node (lf 680003) (lf 139646432968750) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 82464848592904) (lf 1990885) (lf 1990885)) (lf 3424565)) (node (node (lf 1302685) (lf 85767141834780) (lf 1302685) (lf 1302685)) (node (lf 1663051) (lf 1117004865827602496) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1071975465952673800) (lf 16712016101) (lf 16712016101)) (lf 3309923)) (node (node (lf 1466419) (lf 1008893184392560670) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 138003205521416) (lf 121510330671253) (lf 121510330671253)) (node (lf 113039213253971785714155574) (lf 6789140490831622602772) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 89620801388574)) (node (node (lf 8120639543) (lf 112155421147176) (lf 8120639543) (lf 8120639543)) (node (lf 12765570287955020955674) (lf 1130531060959739942) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1148555360443547838) (lf 9076861023945032040484) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 954863182198366262))))) (node (node (node (node (node (lf 1138821) (lf 109964249595968) (lf 1138821) (lf 1138821)) (node (lf 8120639541) (lf 1144026463994478632) (lf 8120639541) (lf 8120639541)) (node (lf 1810587) (lf 1130511270958104632) (lf 1810587) (lf 1810587)) (node (lf 1040449) (lf 1044926379995037734) (lf 1040449) (lf 1040449))) (node (node (lf 5704425477) (lf 963886879429279828) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 112155421147182) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 5368823816) (lf 1892547) (lf 1892547)) (lf 3506487)) (node (node (lf 303139) (lf 900805692213428252) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 136347495546944) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1071986461069115400) (lf 7449976939) (lf 7449976939)) (lf 3309929)) (node (node (lf 16308936883) (lf 9150485867354883948574) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 138005084798984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204444672215) (lf 8560036929110215540756) (lf 140204444672215) (lf 140204444672215)) (lf 954852741804097566))) (node (node (node (lf 2483101701) (lf 123151745310784) (lf 2483101701) (lf 2483101701)) (node (lf 11584834534455200006170) (lf 4295344172) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 9002902921859335503928) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 1117015863829921888) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 918833285130879028) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 747680004065902600) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 1026919682161262724) (lf 9371900838335818137628) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129757137707210) (lf 1117002666804363336) (lf 129757137707210) (lf 129757137707210)) (node (lf 17114718443) (lf 891803990382395404) (lf 17114718443) (lf 17114718443)) (lf 3391869)) (node (node (lf 134702322458773) (lf 9371909846634584522782) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 138004682096652) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 8560036930209727168534) (lf 2039929) (lf 2039929)) (lf 112163272884264))) (node (node (node (lf 2617434119) (lf 954873077803057219) (lf 2617434119) (lf 2617434119)) (node (lf 4094074925) (lf 1117002666804314156) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 129752774836304) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 9076861041537218084932) (lf 3473693) (lf 3473693))) (node (node (lf 3825377289) (lf 7895918118056491204636) (lf 3825377289) (lf 3825377289)) (node (lf 48933703852103) (lf 918834384642506806) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 828753594659684360) (lf 7449927751) (lf 7449927751)) (lf 3293521)) (node (node (lf 57727112241189) (lf 963857187447603230) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 9150593979034708475980) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131123) (lf 1071938082556772366) (lf 8121131123) (lf 8121131123)) (lf 85766403784732)) (node (node (lf 93696104730989123407855638) (lf 139646432821288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 882790749048438804) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554793) (lf 9002758795676143108132) (lf 136905775554793) (lf 136905775554793)) (lf 139648916504620))) (node (node (node (lf 9887797121270128132100) (lf 1117004865827602499) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243487) (lf 100059853537326) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 1108015258624950299) (lf 15101321433) (lf 15101321433)) (node (lf 3375405) (lf 9076870059731589120088) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606860) (lf 819740897712635932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 99135164195684672269221896) (lf 918844280247222336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 972885277557686280) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 11068532865973856059428) (lf 7379517371482252951582) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135043605) (lf 9150593984532266614870) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 972886377069330446) (lf 69827109511255) (lf 69827109511255)) (lf 1008913529384468508)) (node (node (lf 9076653869361651826838) (lf 117653516058664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 828752495148040219) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 1071946878650286116) (lf 2056435) (lf 2056435)) (lf 98966985883700)))) (node (node (node (node (lf 1138823) (lf 5235015715) (lf 1138823) (lf 1138823)) (node (lf 8120639529) (lf 136347495546920) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 1062950674377408539) (lf 1826971) (lf 1826971)) (node (lf 991297) (lf 8781623047872106397734) (lf 991297) (lf 991297))) (node (node (lf 117110136283269) (lf 1117009266760155220) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681079912863791333380) (lf 963886874261880878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 134148203331592) (lf 1925283) (lf 1925283)) (lf 3473723)) (node (node (lf 1368227) (lf 963856087936139292) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1117009263874179136) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 738671705165299724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309935)) (node (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 137998641561612) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775308983) (lf 8707691946493453205524) (lf 136905775308983) (lf 136905775308983)) (lf 1008893184392585246))) (node (node (node (lf 4630683653) (lf 136352529055808) (lf 4630683653) (lf 4630683653)) (node (lf 2056381) (lf 1008905279020367916) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 108862053679174) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 8781623057767711047736) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 1144037459110920259) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217821732469624815622) (lf 1008905279020466228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 972859988789870600) (lf 15638241445) (lf 15638241445)) (lf 3227975)) (node (node (lf 56628003282983) (lf 86864505929758) (lf 56628003282983) (lf 56628003282983)) (node (lf 61028331806791) (lf 8265105225299742343240) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958125) (lf 1062950674377408524) (lf 1958125) (lf 1958125)) (lf 3506557)) (node (node (lf 9002839869819446395028) (lf 4295327784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 108862053597198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147497) (lf 8707691947592964833302) (lf 8121147497) (lf 8121147497)) (lf 123158389325864))) (node (node (node (lf 13356032135) (lf 963880284506996808) (lf 13356032135) (lf 13356032135)) (node (lf 499757) (lf 123151745400876) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 138005084799056) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 8781623065464292442182) (lf 3408159) (lf 3408159))) (node (node (lf 1261038683465875464) (lf 810733698323644444) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 48933166964745) (lf 1008906378532094006) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1062940778772611080) (lf 6912794663) (lf 6912794663)) (lf 3490133)) (node (node (lf 31338833158153) (lf 819741997224280094) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513262256791076940) (lf 1117009263874179150) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 136905641320661) (lf 82468740972558) (lf 136905641320661) (lf 136905641320661)) (lf 900827138327379996)) (node (node (lf 105015777091751) (lf 1008905279020367912) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130522263658627092) (lf 6510288981) (lf 6510288981)) (node (lf 136905775456441) (lf 8560118002699601379364) (lf 136905775456441) (lf 136905775456441)) (lf 109955995164718))) (node (node (node (lf 9961593105863866925062) (lf 1144026468625399884) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 17114325175) (lf 109955995140142) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 1302559) (lf 85767141818396) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 1008916274136809536) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 972886377069330440) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993)) (node (node (lf 34637770711055) (lf 8264961087021922041886) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974708232082422267924) (lf 16844439560) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 65428660084791) (lf 1071975465952673806) (lf 65428660084791) (lf 65428660084791)) (lf 1144000075715338268)) (node (node (lf 31339772813353) (lf 918844280247222312) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905638600) (lf 1062939682415673380) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1711431637323710524) (lf 8781623046772594769956) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1008913530995081268)))) (node (node (node (node (lf 1204363) (lf 116559171977280) (lf 1204363) (lf 1204363)) (node (lf 136351858475188) (lf 1117009263874179112) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056395) (lf 1130537659237564472) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 8781713119864653971494) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 1144030866671910996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377215173) (lf 1144031961552699438) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 828743699054886920) (lf 7315726437) (lf 7315726437)) (lf 3408193)) (node (node (lf 29140078370853) (lf 7896107269240841109532) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551661581) (lf 1144031961552699456) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 747687700647411724) (lf 7315497005) (lf 7315497005)) (lf 3252619)) (node (node (lf 93089501971846011145191444) (lf 1008893184392675358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 138001997414412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323383) (lf 1044916484390387732) (lf 140204310323383) (lf 140204310323383)) (lf 1144003926154002462))) (node (node (node (lf 13221798021) (lf 918844280247222307) (lf 13221798021) (lf 13221798021)) (node (lf 2056383) (lf 112155286831148) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130533262130511942) (lf 15101304989) (lf 15101304989)) (node (lf 3424531) (lf 7969885260326791331908) (lf 3424531) (lf 3424531))) (node (node (lf 963870385950048390) (lf 711654505716105244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035937878814244998) (lf 9371846808334429126708) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 828752495148040200) (lf 16443547845) (lf 16443547845)) (lf 3391821)) (node (node (lf 88859811120685952352403462) (lf 918821190502776862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197556239) (lf 9371954905720602493000) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 118753162035212) (lf 1990771) (lf 1990771)) (lf 3506559)) (node (node (lf 31339772796967) (lf 123151745122344) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 138004279394318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440164409) (lf 972859988790345750) (lf 66528440164409) (lf 66528440164409)) (lf 10939121708))) (node (node (node (lf 9740205152082650513412) (lf 1144024264971190339) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564735) (lf 1008923970718318636) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1062977065811017832) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 1062968266563715152) (lf 3522847) (lf 3522847))) (node (node (lf 237595) (lf 85767141785628) (lf 237595) (lf 237595)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 891813885987192840) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 10920940896786378440740) (lf 963857187447619614) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5839167571) (lf 1144037459110920270) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205941) (lf 972867685371379726) (lf 136905641205941) (lf 136905641205941)) (lf 85767142006812)) (node (node (lf 135801968418983) (lf 954863182198259752) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 1130534358286712852) (lf 8120967257) (lf 8120967257)) (node (lf 136905641107641) (lf 882795692287361060) (lf 136905641107641) (lf 136905641107641)) (lf 117653516083246))) (node (node (node (lf 10134659219) (lf 117653516173379) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 117653516058670) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 127550328242184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479)) (node (node (lf 86441664369572064459407374) (lf 1116978477548273692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044953874296258756) (lf 954875276826345536) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016103) (lf 129749620490248) (lf 16712016103) (lf 16712016103)) (lf 3162467)) (node (node (lf 11142328842320922066958) (lf 86866653610014) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 134704738771141) (lf 138001863180296) (lf 134704738771141) (lf 134704738771141)) (node (lf 113039213253971786519593014) (lf 7969669061156398088212) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 810737553727979550)) (node (node (lf 66524816023607) (lf 1008916274136809512) (lf 66524816023607) (lf 66524816023607)) (node (lf 778333) (lf 1130512369261789222) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 9003056033251550101540) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 100060054945846)))) (node (node (node (node (lf 7158066364012550996100) (lf 117653516083264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516147) (lf 1144031961552699432) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 138001863278660) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251))) (node (node (lf 3691175955) (lf 1117010363385823299) (lf 3691175955) (lf 3691175955)) (node (lf 7822338331541218279556) (lf 819754092523339828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 1062930883167813640) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 98967120789636) (lf 9150503880653881835548) (lf 98967120789636) (lf 98967120789636)) (node (lf 130306960629957) (lf 918844280381472840) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1044925280483049484) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 103916265447589) (lf 9150539910550412492830) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 138003205521420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957968232630) (lf 6789140491931134230550) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 10939269160))) (node (node (node (lf 2617319431) (lf 109962102161480) (lf 2617319431) (lf 2617319431)) (node (lf 4362575925) (lf 123151745286188) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 1130538759688732742) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3490073) (lf 1062957271447371844) (lf 3490073) (lf 3490073))) (node (node (lf 5972877333) (lf 711654507326717980) (lf 5972877333) (lf 5972877333)) (node (lf 44535120453701) (lf 9371909858729212428340) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1044925280483049480) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 1035927981061849222) (lf 1116979577059868702) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 1144026463994495052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 738671705165299726) (lf 16577880275) (lf 16577880275)) (lf 810737553593761820)) (node (node (lf 65424633258023) (lf 112155286683688) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 138005084798990) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077753) (lf 7969741127546529169444) (lf 66528306077753) (lf 66528306077753)) (lf 10939383852))) (node (node (node (lf 24740957888523) (lf 954875276826345507) (lf 24740957888523) (lf 24740957888523)) (node (lf 8523358271) (lf 1144037459110920236) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 1071986464089030764) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 8781695132953935151192) (lf 3227943) (lf 3227943))) (node (node (lf 1269907) (lf 1116978477548240924) (lf 1269907) (lf 1269907)) (node (lf 57730333810761) (lf 1008906378532208694) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 1062950674377408520) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 128654337392778) (lf 810734798640676894) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 9371909876321398472788) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 972868784883023886) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 963859940924637212)) (node (node (lf 7010591510958326464662) (lf 109955995140136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 82468741013526) (lf 136903762043093) (lf 136903762043093)) (node (lf 1121531563521802424) (lf 8707755005684329529380) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 139646432993326))) (node (node (node (lf 5704425491) (lf 136347495546947) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 954873077803057198) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 90162369511432) (lf 1876163) (lf 1876163)) (lf 3473717)) (node (node (lf 15100797085) (lf 963856087935991836) (lf 15100797085) (lf 15100797085)) (node (lf 5302231115) (lf 1144026463994478656) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1098997064119549960) (lf 15638241481) (lf 15638241481)) (lf 3178857)) (node (node (lf 3691421747) (lf 1116979577060065310) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 138004279394312) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672243) (lf 738671708118220820) (lf 140204444672243) (lf 140204444672243)) (lf 86865915412510)) (node (node (lf 35737953542185) (lf 954875276826345512) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037)) (node (lf 1148555359906676926) (lf 828753596270444582) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1008906383028650038))))) (node (node (node (node (node (lf 1204357) (lf 112161125400640) (lf 1204357) (lf 1204357)) (node (lf 4362543145) (lf 116553870327848) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 891813885987192859) (lf 1827027) (lf 1827027)) (node (lf 8523817057) (lf 1062940778772955174) (lf 8523817057) (lf 8523817057))) (node (node (lf 5704687637) (lf 963886874261880899) (lf 5704687637) (lf 5704687637)) (node (lf 46734412161093) (lf 963882476215304238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 118753161494536) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 319523) (lf 918820090991345692) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 139646433083456) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 1108015258624950280) (lf 15906726091) (lf 15906726091)) (lf 3342697)) (node (node (lf 12282388627) (lf 9371846796239801221150) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 138005219033096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672183) (lf 828743700665794580) (lf 140204444672183) (lf 140204444672183)) (lf 954849988058832926))) (node (node (node (lf 4630585349) (lf 123158389325888) (lf 4630585349) (lf 4630585349)) (node (lf 1564861) (lf 117653515911212) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 1130534361507938372) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 972878680488017976) (lf 3227913) (lf 3227913))) (node (node (lf 47832447049751) (lf 1117015860944044099) (lf 47832447049751) (lf 47832447049751)) (node (lf 47834058006599) (lf 98961281515572) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 828744798566531080) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 129757137707204) (lf 1144024264971239496) (lf 129757137707204) (lf 129757137707204)) (node (lf 17114718439) (lf 972868784883023884) (lf 17114718439) (lf 17114718439)) (lf 3416479)) (node (node (lf 6936804533563976614036) (lf 9150593953745941037086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 138005084798988) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147509) (lf 828744800177422358) (lf 8121147509) (lf 8121147509)) (lf 116561319460904))) (node (node (node (lf 4765048839) (lf 954873085252239432) (lf 4765048839) (lf 4765048839)) (node (lf 4094074909) (lf 954875276826345516) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 138004547862608) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 972886377069412422) (lf 3490077) (lf 3490077))) (node (node (lf 5972860937) (lf 9150296715071022415900) (lf 5972860937) (lf 5972860937)) (node (lf 57729796874311) (lf 100060793143350) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 91264834125832) (lf 7449927719) (lf 7449927719)) (lf 3375445)) (node (node (lf 31338833174537) (lf 1008893184392396830) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750395977) (lf 9371954907919625748556) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131093) (lf 747680004065902606) (lf 8121131093) (lf 8121131093)) (lf 107212853215260)) (node (node (lf 93696104703966975552176150) (lf 900818886352863272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882121) (lf 891797948303196180) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554777) (lf 7305739405685070168100) (lf 136905775554777) (lf 136905775554777)) (lf 10939269166))) (node (node (node (lf 43433863536651) (lf 1117004870861127756) (lf 43433863536651) (lf 43433863536651)) (node (lf 8523341871) (lf 900819985864507438) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 1108015261108060268) (lf 15101305049) (lf 15101305049)) (node (lf 3391789) (lf 9076861061328427384936) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 85766202294300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502125765) (lf 109956397858880) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 1044942872669356040) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 11068532865973856059404) (lf 7527091324072197799966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400632900) (lf 9371954913417183887446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69827109511223) (lf 118753162035214) (lf 69827109511223) (lf 69827109511223)) (lf 1116982328255512604)) (node (node (lf 9076653868811560468630) (lf 123151745286184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 90170356006948) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056427) (lf 1098968476817162276) (lf 2056427) (lf 2056427)) (lf 954862087988478004)))) (node (node (node (node (lf 1204359) (lf 10939383872) (lf 1204359) (lf 1204359)) (node (lf 136901614297269) (lf 139646433083432) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 1062950677531951160) (lf 1728715) (lf 1728715)) (node (lf 794689) (lf 8707908129171172032550) (lf 794689) (lf 794689))) (node (node (lf 810733704834072708) (lf 1117009263874179139) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115941660810297348) (lf 1008922871206674478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 675621309442588680) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 1400995) (lf 1008892084880932892) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 1144030862041055296) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1044916484389896204) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 64325255864371) (lf 9150503881753393463326) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 138001057775628) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421719) (lf 9002839851673342902292) (lf 140204310421719) (lf 140204310421719)) (lf 1008913529518686238))) (node (node (node (lf 4630814725) (lf 139648916504640) (lf 4630814725) (lf 4630814725)) (node (lf 1564851) (lf 100059853537324) (lf 1564851) (lf 1564851)) (node (lf 761885) (lf 138001997496390) (lf 761885) (lf 761885)) (node (lf 3244301) (lf 8707908139066776682552) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 1144037463741677664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 127008023060679) (lf 1116991671687970868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1062931982679457800) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 88858040197222780681601030) (lf 810734797835272222) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523106831) (lf 9150548940839411433544) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958121) (lf 972885277557686284) (lf 1958121) (lf 1958121)) (lf 3539325)) (node (node (lf 9002857884217955877012) (lf 112155286667304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 138001997414414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147481) (lf 8781478923887937257494) (lf 8121147481) (lf 8121147481)) (lf 136352529055784))) (node (node (node (lf 2751537159) (lf 1008916280780783688) (lf 2751537159) (lf 2751537159)) (node (lf 499741) (lf 963886874261880876) (lf 499741) (lf 499741)) (node (lf 8523604047) (lf 138005219033168) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 9003056051943247773766) (lf 3440927) (lf 3440927))) (node (node (lf 1261056277933637652) (lf 819740897712603164) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 57729259986953) (lf 1116992771199598646) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1071947978161569800) (lf 16040927463) (lf 16040927463)) (lf 3539285)) (node (node (lf 57728185999397) (lf 86865713938462) (lf 57728185999397) (lf 57728185999397)) (node (lf 1513262256791076936) (lf 1008923970718318670) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136905641320629) (lf 747687700647411726) (lf 136905641320629) (lf 136905641320629)) (lf 918823944650850332)) (node (node (lf 101717107859607) (lf 1144013269854748712) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 1130531059751780372) (lf 5973385289) (lf 5973385289)) (node (lf 136905775325369) (lf 8707691955289546227748) (lf 136905775325369) (lf 136905775325369)) (lf 10939383854))) (node (node (node (lf 1204243) (lf 116553870327875) (lf 1204243) (lf 1204243)) (node (lf 17114325151) (lf 112155286831150) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 90162369495048) (lf 827459) (lf 827459)) (lf 3408175)) (node (node (lf 10551816850382935736334) (lf 954848888547016732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1044953874296258756) (lf 1117002666804314176) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751456828358694338600) (lf 1044943972181000200) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473761)) (node (node (lf 61026049777679) (lf 9150404802561591132190) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726246480931749908) (lf 137998641561608) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 1108015258624950286) (lf 69826975031351) (lf 69826975031351)) (lf 89620801224734)) (node (node (lf 3825655861) (lf 109956397858856) (lf 3825655861) (lf 3825655861)) (node (lf 1117015867454570708) (lf 1130533259848810532) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2089087) (lf 9076770951952484466724) (lf 2089087) (lf 2089087)) (lf 1116991674574110772)))) (node (node (node (node (lf 1597579) (lf 116553870237760) (lf 1597579) (lf 1597579)) (node (lf 136351858475188) (lf 1144030862041055272) (lf 136351858475188) (lf 136351858475188)) (node (lf 1663131) (lf 1130538758749208632) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 9076861025044543668262) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248516) (lf 1008923970718318659) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125908377247941) (lf 1117015860944044078) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 882786895388639240) (lf 7852597349) (lf 7852597349)) (lf 3440961)) (node (node (lf 24741763391493) (lf 8265042150715703230492) (lf 24741763391493) (lf 24741763391493)) (node (lf 100344827939109294114947140) (lf 1117015860944044096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 828752495148040204) (lf 15906726093) (lf 15906726093)) (lf 3277175)) (node (node (lf 93091568025198314593337380) (lf 1116979577060179998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 10402529292) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310192311) (lf 9002983966861419020308) (lf 140204310192311) (lf 140204310192311)) (lf 1144001175226966046))) (node (node (node (lf 1105927) (lf 918844286085726280) (lf 1105927) (lf 1105927)) (node (lf 2056371) (lf 5235015724) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1071965573368102982) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 8560181070686570725444) (lf 3408153) (lf 3408153))) (node (node (lf 963870386419851398) (lf 711654505984540700) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8486466154191170060422) (lf 1008905279020580916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 891802890870751240) (lf 16443547813) (lf 16443547813)) (lf 3457357)) (node (node (lf 100066766635142) (lf 954849988058611742) (lf 100066766635142) (lf 100066766635142)) (node (lf 61028197523471) (lf 9372062992111659581512) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 1062968266563715084) (lf 7986913395) (lf 7986913395)) (lf 734173611149213724)) (node (node (lf 31339772698647) (lf 136347495268392) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 129752774836238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131113) (lf 9076861016248450646038) (lf 8121131113) (lf 8121131113)) (lf 10939269164))) (node (node (node (lf 1138699) (lf 1144024269602144328) (lf 1138699) (lf 1138699)) (node (lf 4362592311) (lf 1117010363385823276) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1130533264412213352) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 1071975465952673872) (lf 3195173) (lf 3195173))) (node (node (lf 253979) (lf 954848888546983964) (lf 253979) (lf 253979)) (node (lf 57730333745221) (lf 8265042165009354391606) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 101160438923272) (lf 16577847527) (lf 16577847527)) (lf 3490135)) (node (node (lf 10920940896786378440712) (lf 1008893184392413214) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430150867) (lf 1144050653250650190) (lf 14430150867) (lf 14430150867)) (node (lf 136905641074869) (lf 1044925280483049486) (lf 136905641074869) (lf 136905641074869)) (lf 107212853329948)) (node (node (lf 135801968418967) (lf 963870381587218472) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 1130537656821645332) (lf 8120901705) (lf 8120901705)) (node (lf 136904835801273) (lf 8560172045895129923620) (lf 136904835801273) (lf 136904835801273)) (lf 123156241842222))) (node (node (node (lf 12013723795) (lf 123156241842254) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 123151745286190) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 129749619933192) (lf 1892581) (lf 1892581)) (lf 3375413)) (node (node (lf 12819095703) (lf 1144000075715149852) (lf 12819095703) (lf 12819095703)) (node (lf 127557845983430) (lf 963882476215304256) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638257865) (lf 1044953867785797640) (lf 15638257865) (lf 15638257865)) (lf 3195235)) (node (node (lf 11142328850567594852366) (lf 954849988058808350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307415701) (lf 138001997414408) (lf 119311307415701) (lf 119311307415701)) (node (lf 113039213253971786519461942) (lf 9002686729286012026900) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 819744752982736926)) (node (node (lf 3825655849) (lf 1117002666804314152) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 91269867634726) (lf 761939) (lf 761939)) (node (lf 1148555360443678942) (lf 8781713118765142343716) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 107214598045750)))) (node (node (node (node (lf 1089541) (lf 117660831105088) (lf 1089541) (lf 1089541)) (node (lf 516139) (lf 1117015860944044072) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1130522266879852612) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 891813886658396216) (lf 3482023) (lf 3482023))) (node (node (lf 5838659603) (lf 1144031964036055126) (lf 5838659603) (lf 5838659603)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1071938082556772360) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 125356406513826) (lf 963856087936253980) (lf 125356406513826) (lf 125356406513826)) (node (lf 1062970472097464516) (lf 8265060189303468556360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438094895) (lf 1062939679260966924) (lf 69826438094895) (lf 69826438094895)) (lf 3187075)) (node (node (lf 101716973625493) (lf 9371900839435329765406) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 138004279394316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 738672807629848598) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13086752808))) (node (node (node (lf 4764803079) (lf 109956397858883) (lf 4764803079) (lf 4764803079)) (node (lf 4362575917) (lf 136347495432236) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 138003205521488) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 8560262135479863541828) (lf 3375389) (lf 3375389))) (node (node (lf 3825393673) (lf 7379409283991684235292) (lf 3825393673) (lf 3825393673)) (node (lf 48933166964805) (lf 9150593965840568942644) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 1062939679260966920) (lf 7986815079) (lf 7986815079)) (lf 3178833)) (node (node (lf 1035927981061849222) (lf 1144001175226744862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644899552838074382) (lf 7896161338824648720460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 747678904554258446) (lf 16577880243) (lf 16577880243)) (lf 819744752848519196)) (node (node (lf 65424633159703) (lf 116553870065704) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 1130485979774369812) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032793) (lf 8560036937906308562980) (lf 8121032793) (lf 8121032793)) (lf 123156241842220))) (node (node (node (lf 24740957888517) (lf 954875276826345539) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228309039) (lf 1144050653250650156) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8781713147352444665944) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 1144000075715117084) (lf 1269899) (lf 1269899)) (node (lf 48933703852041) (lf 8265105215404137693238) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1098979471933243400) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 24741897609229) (lf 8264952079822667284510) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369477) (lf 9150593983432754987092) (lf 48933972369477) (lf 48933972369477)) (node (lf 1103514964915290292) (lf 1044926379994693646) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 963856087936163868)) (node (node (lf 9076653869361651925158) (lf 112155286831144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 1062934734277804054) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531562716496056) (lf 972867685371740196) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 819754099167117364))) (node (node (node (lf 46731190509587) (lf 136352529055822) (lf 46731190509587) (lf 46731190509587)) (node (lf 1630403) (lf 1008916274136809518) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 91262015356936) (lf 1876131) (lf 1876131)) (lf 3506485)) (node (node (lf 1843359) (lf 810733699129049116) (lf 1843359) (lf 1843359)) (node (lf 5167996939) (lf 116553870327872) (lf 5167996939) (lf 5167996939)) (node (lf 16712016073) (lf 1062977062656868360) (lf 16712016073) (lf 16712016073)) (lf 3211625)) (node (node (lf 3557187603) (lf 1144001175226941470) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406084) (lf 129752774836232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538391) (lf 8560027921910960783380) (lf 136905775538391) (lf 136905775538391)) (lf 107212987432990)) (node (node (lf 4362543157) (lf 963882476215304232) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 8560118003799113007142) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1116992774085738550))))))
set_option maxRecDepth 524288 in
private def p22574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379c29b8f3f0d4a1b9c37d8f4c9e7f09dc79f8de29ef314bc6f245359bc63dc46dd8f771bd21334083803f04ee140429782ed1d7a37946ea85f10a0a3de4352869f0dce1c7c37d86a90a6a11d41568d1b0ac60c5445988b11692124418183229ef3378c28082ed1baa3d3c13b8f3e9eef074c6cf80b91afa086c0d18f758bd2379a29ac5351e9b11d42978f4c9ee300fc13b810d09aa3afc09e8d9f03a237a478a86ab0e421a847b88f738182377a7b8c2771e9e02e46be8f5d1e7e3754255806e9ecb051c7b24f6f820e00f4778c4cb1de13db60e8813c9ed709d4013828e8b9700fc7a785cb0bae01546f48dc90c5206e4373865f1ec5019e6f0853100cd01be13e806e9ecf3d3c6ef4f418b3e076c6cf40679bc2378c0338f671b7600f478b86250e421a8475082e91e813d9e7ab8f4b9bbe134c7b38f4b1b913da6320864c9ecf3d5c771c0cb1bbd15ee17482b48aef3b8c35044738af611cc2bb4f419baa09d47a04f5789a609fc17582b480cf378c6f08dd91eae00fc6f08f4f00aa18a4373865f00ce06cc7b18f659d7636ea037c03300dd3d8e08384cd02653d8626a8ebe9ebb0d741bb828f1ba9019e0338f5d1b753d7e39386eb08c53d7626a8f5b821a04f2033c03f1e9e015431486e70cbe18ac34886b104ee041c26680671bd23c540998d9f03663d6a7a7c01f004e008c7a74f5b9bd21334083827717d2189431586290e421a4437386f70d62197c1568133071615b405984750a0614146f284cf0a5209bc22e85fa80cf00fc2e580671b3e3d6c02a80b9003e009c7a7cd7d1baa0ddc13e84ab00df0bb41504067899a041c01f8277074a3d3c0e980b500de01d46be802300aa3b7c31286290e421b9c309865f000204c40338d529e9f1334083803f1eba06cc0998f4f0cb53d766e483a5018a02d403a8d7c9eb71344266810704ee189431586290e421a44373852f0dee1ac432f8de51eb2141429a84749eb309dc08384cd02660ab40d9838b0b3d3d5e6ef8f471e923d4c2e68f5583a608627a9cdd91bbe00fc6f48f431ea31aa47a7c71f0c463c5a7a6c5051bc93d2e75f8f498182367a7a3cddf1e8b032c6e44f4384ee13241c682ac9e83009c79fc28d062a346a79ec5bf09dd3c6e78d86609e770dd41504f399e623cde2db8de69e6b135c2db8f339e0a379a798c003001e0de40d180949e5f1b9c32f4f2d8b5a37a278bcf1700a93cae24a84ee9e5312242944f2784ea128c1b0828e876b0cdc6a943b38766101c1da4e95809a3a52792c35707613c8e29c84b509213c861b1828e9e3f00e46a94e7184fa39c278ec1bf1e0d3c6e348870709d53c6615d82e709de12646ea4f17804a008468d4f1589920e4c15641e58dce18a20f1c1e3045e0792789c4a90ba21402788c4a90ba61402783c1071e0d197632e8f0f8e2a18ca786c3a3056d3c2e0038003015d3c2600180b09e0f130c02281329e0b14e42e4859e836309fc15941ad836208a40d64e8b809a3a2a781c3a105651c4e23a85730dee1c843894f01848609345154eff8c1e181451040b788060ff413685fa816702dc00780b28e23161c75e4575897e125c29b84e90dfa1c7c38885749dfb08341038aae8cd31c3c3344efb898213ba77cc15b02ed049625c81248b431a443834119820a00a40b081188b3b167424185a09def09f4218843305451a0e38e86829deb074c1d74ef386b2150276fc03f1dbd3bc60dc81329ddf00442484eed899a0aae13b82aa9dd709dc02382ac9dd300cc0484ee7821a136c2484ee58dea188a771c7210c491b1637386c49dc33b5435f4edf84ee0aac02a86a90e3e188a76ec3670e531ca4365c71d0d953b6e24885e50a7a106276cc1fb04162b0a76bc27505193b5638f86a88cb309d424c82d3051918be31786589da7126416b84ee9da301d404845fd88ba09bc2fe4ecf886e0a4419045978bc611642cb85fa9d9b035c13080a101e13b2e06b826500d203ca764c399012f187432740938126001c04b4ec780660a7230ac0010c2a184a761c04b1d853b162f1857d0bf6101c2a046398e3a18e2761c27f0756137415c4ec189560a6a75fc10d039e04f275ec26d0bf13aee08684d502753ae62bc846d09dd3ade21b83249d6b060c0ef4eb380663ac61be80949d5f01d405a45ff8bc617fa756c27d021600d400e4eab86ae1062754c4b1063a0a6a753c4b1063a0a8a5dccbbb17721062752c4b9006a0a7a751c6e70d49195e39086569d43134c74c4e9f860e106274cc27f05693a5613f8e988c973a54325433b86763a7630f86509d37178c2fe413f8bc604fc26d84df0bfd3a6627082b49d2f137c09e4e958e661ba2749c27f05713a4613f84e1057118be38a862e8d731ccc35c4e8f88660c82746c7210d413a2e270813c8da31ccc36846bd8c821baa30fc61f0d79199e39386668daf1bcc36b461d8c3a1b52744c6d70de61a12743c67b0e3a190a2fcc5e30bf13a1635087210dfd39ce12b8e729d071a54320c7270c813a0634a86798e4e19e273fc2810506106273ec17d033139ee1aa83989cf309fc26c8e7780960ad273ac0d5085e038a533c25904ae299a739c17d038939c625a82a08deb1c7c32d46118c221bd423a46738e1e19ca336c7330cd939be1ab83828e4b1c9c3924e6d8d261cc6399864a8ca71bcc32946478e661cc2310c6210c8d) (ReplayFast.packedGroup 6 0x3d92290c5210b573cdc6f445219bb21a9429081d30b56135c7828de70a5a17a46f145ab8d4a16bc2e781d30b5514866ec86a50b9e32e401f8067098209dc2728d9f1ece36ec38480b91afa1484179855d1bce125c77d86fd0e3e196c3548f411e0d1c266ec86a51b3e173c65c806709ca02e46be85210e120bca79acf3500cd3d9e08681d109be04e2352cdc90d4a32e401f8f168d4b019c260862b0d221c1c3524f659d72019c260870709e13d7e6e480bf19713d461c58f5105593ae6348862b1e2d3a5e024810d03b63a5a38dc7070e363ae27a4ce8b1e913d662df80669d67125c2dd8efa83473b4c2778dd5092e379c0d18eb29d17043474542b989ba09fc15c4f4f886211a27a3c04b056d3cfe1bb83f09d2300f4748810d1b750ae602682b88dab0fec36a871d0dbd3cde2d680669d2300f401d8dbb1b3e3a2e0e78e8a9cef17040334de19ebe1b222d3c5a71af91c4e24b85b71df51c2679b855d8a7212d42ae46f989be3db2352c0670b8213c22d3c02300a9168638286e70c5201522b9c04d1d21148603382cf04ee0fc41ae83771de20de46ea8de70b6e009c14783b59d0a3bea15ac62b0b4213b209ac5a10c55019e09a806705763784269827f0d4a32e41da8de10ae632e415a8107076a378409a84d304fe019c15d8f111eee14046f38dd50926129c297827505b2378c6f28ddf098e14147818de90a6e17c42d385210e2511b6025846c8d4b39dc6cf45cb84fe012c1d582b68a430e2c15942b59bc204d4269827f00ce0aec15a8dba893b0df415043b59b9232e409a849d00960ed224ec13500ce0aec7508de0856b013415a41359bb2019c6f0849d0b96175c09a449d9bb2019c09a8067093a37541618cb8893b378403382bb0a5e37942988de30a0a131413b84ab0a02120c26a84d10d4a36ec6f48de7020e17c479f849d0b4e1c4c23a82a70df2148438a87088b97376403385cb026b04d46ef45cb997237640338de10586375403785ca8d0f0dd41f8406f895601ba2e5cdc903b303146be4135859a32e2037c37700dd03f639986870449019e6f0806701fa012c6cf8cb9026a07642b9c5d71ee5076665c804b1b3e01346dd80131ee6134c1758f130a5e379c6f28f031bd206fc2d385f115b23af459b41359972012c7b240fd9bc2019c07e8dd91972172c6dd84cd026a16942eb85cd0ba6377c6f48de703b20e3429b86af0dce1c642b985f11ef104d66f0806701fa172c6dd8dd91aa600dc10c81b3099a041c7a781350cc21a443588f469e9f05bc7bc4f479ea63de27a0c0a505593b8e29c85988b9732e40248d9f1ee601246cf80fd1bb200dc00885d7017235f479885cb0432379c13b81b303a237a42648f150a6e3d022e5c4d5072637a40e8813881fb37246ec8cb91dc6372401b80031eca01246dd81470b9603146be84cd028e041c7a7827700aa3d1c31286291bd21c8437383a50d42197c7ac8f631da20fbc0d980fd01653d961da8dc89eb33bc47ae4f53898a0cdc155406780ce32e21c4c10d1d150e161c283ff07113d2e13e82a09e831abc37387190b4e15e2238c47108d63cbe0db81329de30ddc1bc8f411ba916be1d281d3016516ae5f485fd0b3911ce0838ef088df17c4239446d89a609fc1758f0c827b3cbc35740679bc2019c7a9846f027a3ddc7b3413d8b5604f47ac8dbb028e37246ec85311bd200f4249846d08d6378c24e849f1bce37547a584830d4a377c7a1838d0d5e1b9c38c85af036608622d7cddf0b5e15e27a5c5010a5e0bb46f28ddf0be216bc7a1838d0d5e3d2c2b945ab827a3d646dd81471b92124c23584d10a6214046f1849f1baa0bb41748ddf0b5637627acc13d092613542808f651b923afc6cf8f591ecf375424f8f529eb30bb47b9413d827a3d4e2988de29e8f00f40dc81330cb61c7c311805501963d9a7a0c4a31bcd15f618d84188af715f4248413d827a11be24e8de70ba2174c7a341d9807e3d0a0eac1d503b208ea09ec5311bc6127c6ea827d027a134c2bd413d9bc6127c6ea849d1bce124c6ec813d090613443528f52827b00fc6f1849f1baa12746f3846f08d604f46ef8f170c561a443588f431bd214e4237846b0c5618a434886e70d62197c1568f5907160e3c7a08dba827b00fc7a782ed06ea015431586910d620ab41c583f080cf3784033853102791bde39086f708e93d5e05c8d9e9e971b9c38c413d9bc604f47a58dbb028e3dd21dac0bf1b3d04f61da8f57027a3d2c6dd8f71028e08646e44f719bd2377c2978ebd1bca16bc2f88f4d15353d2e1da8f571e9504f66ef813d1b76051c6e480c11eaa367a09ec4d3021a3dc409e4f7789a60ba425585009ee3377c0e88f449eaf3d5c1dacde31bb209dc1da85a51ee212ec26a84cf09a236ec6f28de9020e051c2828dc90bae174c6ef8de7071a17c429b87129ee33dc46ef80cb1eeb37242e98f749ee3175c6e481471b7614d6086813a876b376401f8de31eca37247b88dbb0a6a08642678de5099a041c0d983b50d5e1b9c32f81351e9b05bc6a94f3f8a6e379c352c3750ab10ed62678de5076a3bb22aec37d0346157229acde31ee236ec26685351bbe16ae10c803f036603040638d9f1afa074c6f4821b1e860e340d186af1bce1b9c2d585370e3215e229ac2191bc63d3c7b88dbb099a041c13b8f771bd214d425584a91baa)) (q (ReplayFast.packedGroup 6 0x1b841fd46178db60fea309c6e307f517f636e83fa844b1a3c11245fb8d1608922fbc68d0449172e344822480e718d403940018c2e00022d8c619000116be30d80008b571334023832f0555165e26c81b08afb010c7a9455d808e3d8a092c10b024912862f28ef28233128408c4541808e3bb2290c4511d95143613e8ec689d709f4754449d84fa3a9a237c27d1d810fc60248ebe82bb17942a0410f821e05721d4c5e30bed0e9e2f185fa8273043409c430785020c1a075c0d901d5048e0858122823f042c08f41218216048209bc10d026d0a7613e829c854709f415142b98bce143215bc27f056d062e088818a823b042c08e40f981b603e214fc27d053d0a6e13e829a856713742e542a180923d82146c26d0b2d06fe2f185fc827709f4752405185ae0142033c4d91d31015e0e5823a80a300b47698e8507e100de0338cb9006e054c6e48051007e3a446ec40519972019c01b814b1b7611cc0338cb9006e052c6dd810d02a637240288ddf01820a32028ccb900ce00dc0a98dc900ae35f46ec84c104ee0b3c028838b055a1abc3738705029636ec0df8de91e6e04ec7988de7092e13a209dccb900ce37642608277059e01441c582ad0d5e1b9c38c8cb900ce00dc0a98dc9029636ec0df8de91e6e043409d813709b606cc2378de480af32e40338037029636ec08681531b92015c146c28d1b3d01460338cb9006e052c6dd810d02a63724028828d839e012409b40519972367c7b98067197200dc0a58dbb00a2367c02b8d7d1bb20b3c260827702a637247988de7092e06fc6f48f150b521abc373870509d106fe0e885cf043101466cf8067197200dc0a58dbb02a637246ec8277059e00ec6f48f150d561c8402883930c2614d426d8de50d5a1c543198d1b1aa60cdc02c88730002068e04d806a80af02e465c403b821a1be201bccb900ce015c15d82db059e0b8c6ea8dd91bbe09f40d18037007a00ec6dd8d9f09c23c320d1ccb900ce015c16d8dd504fa0b8c6ef82cf1bb20aec0d1837700660a842498477096a379c159838b07420e8c6f48d9f097e06fc2d485370af21c5c385870309d5068e0d18cb900ce015c16d8dd504fa0b8c6ef82cf1bb20aec15c83a300963a2c15b8dbb097613746f483a70cc21a44383828d1bce125c2d484ea874f09f402582b709b2379408384bb1e9a04c215cccb91eae35f2147c4dd1e05068e65c806700ae0b6c6ea827d05c6377c1678dd90576068c1bb8033054211dc7af8d9f07463d1a0ecc04d1d31068e6e481d9197104ce39386c880af32e415c8dbb007a019c15c8dbb09860a3c13f813300ae377c65c8f590b5e35f42908d9f074e0ea42ae8dd5093a068a2aec0671da6127638286e70c523c5a15cc28f0572015c6ef8f4919710fc613a84991e410a3e15c81330716015c6ef8cb900ce13946ec82f704ee130401f82ad0d561abc39086e70d421c1475980c71bce35f41478efb1da6124c6ea827d00661272147c0c71afa019c2d285b11bd215746ea8499004e0f4414741a38066019c5f48be709de3cac24984971bc6379c1be82a31d4e15f2099c0571bbe32e403382b907e216ac32d8de9097e1a1c03a86a900963a2c7578dbb0366041c01e81330cc21a4438381a28d53019c32d8de900ae377c2728dd905ee0e344f946879972015c6ef80c71af9196e2d583f1057232e40e985af1afa3abc01b804b1eca37622d7c0571bbe031c65c45ab8a42367a2d3ce8304e5148602b8ddf018232e21f8c0571eb2377a15cc0571bbe3d1465c40579972019c290805707160e841d18de91b3e00ec1f881bf1d720ae20dfc1b3037e0e246dd43f180ce015c29083a11e590ae625f871a80af148465c82b91d220ae42908cb900ce015c6cf865b0b5e16ac6f484bf07e2169a32fc10702de04c21f8c04b00ce3abc0d981cf1b76041c09986610d221c1c2778f19092e3bc46f385d507e116ae2d7852100ae367c02582b91972019c26e81d31e0a3afc7578de71b7635f424b84c3004613bc74285aa8b5f019c79685a500ae367c15c8be90b5e074c2ce8f350bf9196e29080571b3e012c15c827f1972019c312862b0c521aa439086910dce36ec35087070cbe041c261813303663abc05a8d7d000e008c2d58de91e6e13bc78c8493092e12646f38f3b1ba916ae0258eaf1afa019c26e85cb1e0a0b9c6f38dd5092e0d9404ec275051d015e15c852100ce1aa46dd84c300ae37a478e86610d221c1c04e84ef1e32125c24c8de71baa0a362ea8686813b16ac02bc6a91b7632e415c85210b9e02e46be870900ae37541738f3e80af02e46be84dd00ce130c083827f17d22f9c13a8499004e13bc37f86fd0e421c7c35086130cb60a347ae8f0706120fbc0d9809d08ce11942cf8001091214f402b8e9e8e13137403384c30e120b9c6ea849909da1bf438f865b1e0e16dc0d98f328e1309fc0338f39056d1aa62908473821a0134270813a857332e478f8dc905723c5c65c42b999723c7c290827f00ce18ac31486910dce1c1c32f82b900961aa46f484bf0b6611cc78c8dbb09c20ada354c06709ba172c73b8f1909863a5c6dd46a5820e04ca15cc6290dce197c31586910e0e148413f80671b3e39dc3528dbb009a138415c82b71bd212fc78c46a5820e130c79742b98572148665c80671bb209dc260803f1ea214846ec8cb9007e) (q (ReplayFast.packedGroup 6 0x399a037c62b0066067470b8d6f1a0e01bc733814b0986064c1be8e6b092e0a7c73082e30b7613c409a84ee853f01bc733862b0066064c1be8e6b092e067470b8d07029635bc02c802100720ddc7a5829d09720c246fd829f0c4a1ccc02a429f9a0e0084314865700c6046c070818d0125064e0ce8e171a0e01bc733814b1ade0aec27886231daa064c73082e718d1064e0ce8e171a0e01bc73384c31ade052c15d84f10c461bd401c86a503ca1c1414f81931c610a7e0ce8e170986341c0a5862b006606dc2e18db709de01d424d84971bf639ac0d28eb08327067470b8d071ade01bc73384c3029613c40f287051a363cf2037cd6f1a0e00843158033033a385c0378e610326394426682cd1cb20cbc76f81430e1e37ea0c9c4ab0c5601bc0c984cf00660ba47a58373053e102475081b100960ec214fc62b095600cc1748f4b06f60c9414f462b9a0e366c3158d9b0e36399c0ce8e170986341c0a580231ade00e45f3805503ca1c1435a8e4509da346e249849b092e37ec73580351b9132e625c8dba98d339445f4c5ab1cb11c6e29781928a1700c439043799a0e009c1ae837917d20272193c031096e069409142b58da60e520e5c4b9006a0a8a0d1c49b056906760c984db1a0e31a463381a30a6a04e400680030a5e399c0a981511c6237ec0e681cb033a076611d850b021d068e0c981a30a5e399a0d1c19309b635bc68381a3064e0aec16781d91ca10c9e68384f11a75068e0c984db1a0e35bc01c86231daa14d40268e51059e1304155832f1cb1064e0c98d1b1a76068c683870503ca13c46b741939cd2068c68d81931cce0c9c6fd849b097a13b2278c02100720152193c4f11cc232e40f287051a3634ec73481931cce12f40d18d070d6a13b47228493092e396401a8e6b0e360dd472883271e9513c665c81e50e0a346c73481931cce12f40d186b509da13c47228493092e170c01a8e6b1b9238c265ccd071972346c6838d3b0042068c02a4dc98342048a6ddc0351e95367e01084bd056b0ad402a4d1b8326399c5f3cd070e670b8472c4721895a1c5e0cf81228c4f012c75041939a0e34ec0108d1b1cb2068c0c98e6105be0154313862d1cd211841a783311add064e0d18d9f0e2e341c0378d9b03261c84315c0c51c61064e0d18d9f0e2e01bc6cd8e59095634ec683862b1bf600843998e5109a62f9c7898e31035a064c4e347179cb234ec6838e4506460b5438b4d9f8c5637ec72c82bb1a0e34ec0108d1b034639a402a86251d1a36ec6cf8e449b77129436d4d9f85d239446bec4c50e37008438d4d5386060ae2353c18303c118ae25681210062366c01a8e45023e341c69d80211a36068c6a98e310e42068473584a306ca0274353862b00a9354e6cd80c51a0d1c7638e8d069a37341c65cc0391add1cce0d18e691a0e1c7e262871b865a3b7a0d1ce6903461c6c733871f0e6634ea38fc003000e0014683871f1a0e3ab43908dfb029a38c25f4c2d91cc11cce38d8e67003e000c6838ebb1c2e050c0a38dfb1c6200d40188e451b361ccc7288e59065a0c442a080c70d56398474685d70516086c1b281a11cd52f9e26985d705d61402399cd070172031c6db846d1cc11c6e0018d070296054c0a88e171c6237ec0188d9b0e3636dc393c1cf026d1c6e05c8d06834739a46838d3b03461c6c733814b059e385c2398e508e37341c3908e31028e385c75d804d0e351c8668387271cc2175c390871b8e363942393cd0705be3962390cd071eee1c7e722871d85aa396238dc2c91cb1068e6838021009e1c6c733870f1bf604140a1814d1c2e38c426a82a11ade36dc02c80b90182366c730806f1c8a09d429a804d1ca20cdc2be86ab0d5a185478781a28e37341c0a5815302a2385c7188dfb0e3601246db80b91b36067c08e471b8a6a11dc090419d833a047238cc3111cb10a7e174829e8e2f0c444f6471587fa0ec2387c4ad02411c2e25c81208d9b046c6fd432785760b9c35a8e4486470c8c2008326876b12641da86a08d931b2435046bf80560c441a586c10d7e3a3476a86cc8e130624250470781da1c0e22f81028df70c3c32c46f9886611a2379c49509d11a8601586a08de3101c23446e789a2171477146e587021b8e20783208dc318b435144f389e611ac278437d86fa39c236fc45d01f11b7622b84688db70c4476b46cd9dae11ac15546c99d0a1ad232ec65d1bb60b4c6e946c38d6a126401686ff1d1a027235bc4c105551ad624c84ec8d67136415b46af9dc20d3a354c541027b04f42ae46a18622196234ec5e10a72177a32ec2c7057a375a098c06d0cba04c22bac4db0a6911c62d48574827f043409f4045808a11c2348c27d1e451a3e13b8f1481c7035407140ef81ae03ba079c0d701e5046e082811a81cb035407240e781aa039a145c27505151a360f58e7281eb035c07a40f181ae03c2097c107025d0ab613b82ac8263041c09842a984ee0aa232ac69d0ca9192634e86488c271bcc309468b8de61bc2344c6f30d9918f6379863c8b5f1a442d7462b8d2218aa2d8c6e70b611a1e37386ae8d031c3c35b467b8e1e1aca331c70f0cc501ce38e80728cc31c7433d45fd8e4e17f22e5c7270b95196e39386b48c2f1ccc30b46358e661a02319c70b0e2d18b638a86c28c531c8431644758df611d21fdc6e507f5186e36f83fa8c33) (ReplayFast.packedGroup 6 0xc9401d8c0f00d6317419880711d1a18a403d809b02a6315406f8c2304ea0c4416a88591dae018c251807f18c20c9c5e840df81ba037c09d8ead05da012462980c117bd026e20b8405064a037406f89fb0622308c09d8ead057601346be8c3280f703645f6814d13f6235403089b080d700ec607806d0aea012405f8bde807701b4010805900f6026c5f6803b034611cc13b8c32807701b4010803900b231745d88c55007630cc13b806a80770a8426a840d0826013401d8e991d260bac1d8409b80b201b403d8e8d0042105c2028325081a104c17381a318ba01ac74582b3009a1384611803b1d323a4c35083b105d63152035c331007230cc164857d0d5a3d9c787819d00d6026c5ef80490e4d026e206841301320e4c04d83b710e618520d1c039081a104c06d81b709b60fc42398f6717be0edc619819d065e1a3c1c986b1132621cc04d85ae80f700e4355807118ba06dc26d83f108e63d9c5ef8c330d1e0672038c6ab08e630cc164857c80db008401c8059082e10141928bfd020e01ec5ef81a3028e39840a18c0f17da142c5e88e6900e20b9c30a86310a5e01b41988c5c85cf09dc13a8c330566308a0d1cbfd007201640988c5d036e13c477281a2836f0b840db41a380b200e45fe813118ba01ec5ef84f10c4a188c7468ed50b5630cc0d18f07036f14bc62a41a38042105c2028325036e303c2978c550d42308c15981a317d90ace2028413027600d425c81cb05ce3724091819f070501ee5fe8021007201ec23684f10c4a188c7468ed50b5630cc15986f50d4a06cc3e842b388d6130c2658c5518ce0acc17486db184511b616482e105be30cc62a846d18a51f463118ed501ba036c2d58c33009602ba098c16f098e0cc4098407b97fa041c010803900b203640a38e610286303c5f6850b17a2399c734806d0c6223ec3e8807b0c2939a60b7852f18b9399e1978c3308da031c62941a382860b8426181a29cc32ff40a58c549cb31b8476b4e51892a052c2764d9f89d23a143504c37881a08ce1198e9a97732eb4198832f186d2ec6170849b02a2367a5d6c417081a10142098bb117720cb45d64e45859235f2718c58507591ca6043872880ff3a3430a807f051518be31780648913122428d42ad807e0ab217ac27d04fe0bd260dc5f116412e5e240851a97232e5c189830f17212e5e5cb8315183506f62fa81bd02e5385e0d0811e9bf7018407243198a2e146424841938686107c03080e503260c626f4c6830d2d379e2118216815302a4055801c9bcb09f4140831e8633107c18c4de38882111458a4ddf85f20bc42698e929bb71114223897e9bb338ec67982c31c911ca6213854b0bda1ca46ebc35507820daa6eac23f0e35374e65f8df1029637026ddc4890abd36de2c28459074d366e2c283b09adf0d5430b4d3b80d2147c0bb4d1b89be04e2683c3ff076131a60ad812902e53196330819697d312cc0904be781fa19940b247338e3a05da396c4b3023d1c862c383a68e3b194c33a4689825205c233fc66b0c42039a1fcc1990cee19fc07e868907f20daa38dc15b02cd1c6628a842b0bd90c6617e83188d9b16c423a46b588120c92340c4b11e95184e309872c862f0bf418b465789b604e2315c1d10761186632486ce8bef114403480f48b8704a40e1437b9d3a0cf21bcc17d025217dc339817286e7135c2cc435f89ba06c214fc451014e0a9c19d80f4842f020407141a58d960d9a0c9c6810c89064625b811e82db190431b412f8062047208dc4ad023d03de08f811d08ee000c29a409d82ee19cc2fb409584de11741d3407388ae0e9a037c61f0c310116683819d1c2e18ac0228143032600c46fd4045808a0a7c6838d6f007201bc722802700aa079438286230dea067470b80730d4a06cc04a8e67093213bc2d28215008a0a7c6838d6f007201bc722802700aa189432b862b031a067c3664095833a385c6838d6f00720a7c0378e45004e015431186f500e61a940d980450c4a195c746862b0a1602546fd8217094a063408d40959a0e009c2eb85d31cc23c9c7354073833a385c261871b1ccd011614f8d071ade00e40378e45004e015431186f50c4a195c74682750c5601e40ce8e17020e3194718804501ee06cc0f181df030e1a942ae812f013205ec0c1846b098639440b4816d013a399c1ae846d012a3984018835f1a7637ec02c811b032201ca07bc0f706f618ac03a829f1a0e35bc01c806f1c8a009c02a86251d1a170c728804b016a0e8c7308f271cd60dcc0d2837901f6024a2e1c29f1a0e35bc01c806f1c8a009c02a8623033a385c76a8be886fb130c2e18ed281ef38c414f8d071ade00e40378e45004e015431186f50c4a3a340ce86b51c2d0116718829f1a0e35bc01c806f1c8a009c02a86230dea1894746819d1c2e01140d986a508d60df2022c0451b6e03dc1bd4045853e341c6b7803900de391401380550c461bd43128e8d033a011470b46b59b6e0116022837d9dae1c6469d437b8c5601d414f8d071ade00e40378e45004e01543118ed5033a385c05780b300960e2c72884cd055906961b9829f1a0e35bc01c806f1c8a009c02a86250cae18ac0c681a486e701bc722862b094a0c9c6fd40738bf601cc30a41a5823606946fd429f80de1c74722406f80de34ea0c9c62b033a385c6838143028e052c6fd8e310e42)))) (q (q (ReplayFast.packedGroup 6 0x36fe6df8dff028205346594dff9bfe050c66d4dbf9b9a36fc0a38cbc9bd737ac798814502a23322798ccbb029636f26f5cdeb19ee050c7044f2b94f226ec2738a6c9e27120c23b85589e1b09941308a649ddb0f541e68b0c9ce3095c53545c384be170a47dc3c507aa2c4a2a9c00d11f503be13280d701dd15362a685529b17097412d89a89b0709941c94169806a1cb419140ef8e6218d407e80ef02d207026bdc17d1e512fde7768bf69573098479541d9896e156a0c3c5491571005600a818703b107b60f689d9139a07ac4f3438188720e020ebc26f1c2e36dc05a407783ae01da6b1cf131e622ab2650c54b0112328229ece7f0a7a1062101c1fd04062c5a6a8ce7102a63c3229fcd511ac60544738418b9b06362c0a28d7a80ef01dc29f818a9e6b05146794f2588b63c9255cc5471571033606680f09e6705f40cc4f319e26082c55f4f2f8afe162418c4edb89ba3b6a796c0871bad049e2fa8561024d3cae327868303893ca60ad82450b9507160be81ef03893c9e12485ec9e47120c7944f2183d6264a0ccc24703323c1a78bc5851e2d3c7e0be8c64833b0fa40ce4f1d8a1e150c2f64e8182fa07ac7404f198b1a177a093c22102f6049a0ccc08903313c5e1ee8f249e2b028c0674c6598ca17ea789c1ff040a2c5a787c4d3092102b613580ac9da73b4c321485990b22ab2093c1df024e05ca250c25b04e505e60c4854d094105d60bc821f02e93c360a68d569bd337a41394f07848e10a404480e28e4f09843934e8184e63a040cb4e878be22c62560cac10c0a2ab20f6c1ed153e07f456641ed83da07c455641999d0e06622a9c55309213c1611f81649e07000c0484ef388a609a40784ef18c921b626becd7d159a07dc4f342af855e0bda777c3c9162118f6342863d01a13bb605280a1134122ae4118605115522be4138605115d3b961ab83db086e0a441bf4eb1886e3ac2755c4371d553b8e04c82b29cd715143084ba1974228f2394ce6b0e513b860948cc49dbf193c769c639019d3b2e03c8dd6871309ac1c4486390c2218c00e4ec981b239fc21d88628117155c21c808a98ab150c62a472184da1c82763c1a7096e06aa394c729163139ae3028e6a9d832be475fc605168d3aee51e8a5d8c0a2972741c44d07823a0a045c08b1d610336327863901991cd639a85f49d732e7411d42098412059a759c15b02c53ac61ee8e6e9d5f161c0f040ad88b602b407c4ead8ad20d541df80a7073106d632686510b9619cc0da4ea984ca099c4d44cc58e3a05c2659ccc51966053c6654ea78a4e17e2633c52518cd3a962088403070139ce2678e729d3f0d541f8c44d07e105b60b680d29d2310a47484e9d88520904748c08301c5354e6a989e7041a2c5a73bc0831bad39d673b864e8a9f093c73a418586b615fc2a781849d070d541f84e7b858233aa73bc63901a139ce26885fe9ce331f4640814f1911323664685e9191539ae3008b169cd314bc0df4e678306161c0ef4e618a3a3a6a728c6571a3617e270bc587012937ee10387ac8e170f0473d41c38cda18d40b985f103850e262c680ad03c1071605081c4826f10e438540499a360e2409b804907653756052856f038d37260b88221038135f610381f313b104fe22e826f027d354e1058207143d319e28b8d5298c314742994c5d806a06b2173c1bf0a4a0b9a284c509021d315608981a88e571cac30a47fd83e21ff2629c3fd0d6931163028a988377035c398866d037603f25f6cdd5041319a432241f5841207d450f4209841207c45704bdf809214d204dc26d030613fc5f687110b0e2f7c14685250a4e02540ef81e101363b9c00d80b0988315640d64c3388a23b320fac1f513b130b61488322984706b401a8384981f18345a2413f827e012407c4bfd85260be25fbcadf014625b20c2c18502b92fb60c2854f1d892f7e2aa85da8e6714841328732837705c40dd80ee97a310ec07548738b2a21ca5dbc0031d260bda5d0c60d14b52e761818305021d2e6e12d825712d91c3612c870c96ff183450f470d84ae29a2362c6c50e192da605380ee936311ec23b859e932739b413948fb802a02d229ec53d092121ce2c884908dbf0fa436f48598c1a2afa3e8c69304e50c6e32a831a8e5318345b44727814e1c6622680f08e17022c07546df85220e1236dcb550a4226a214fc261053d1afe15e86be8263010409846c9898639420c9c24b03250ed616383b48d570b4c364446b887211aa18ec4410639125e25e86f2836f125c0db468f84921ca210bc247042d0df60a4837c8b57092c2d54631896e385a30ac24d0e310a3e13f828e806b00d43854125806a04922d5c42d1bf5162e21685a71bf515ee2138083049e038a251c5810b160c62236c45704da0e9a235c08b082f155c1c14413973a2e6c20c43f19d9203c21c9c44d014603c218ec3bb1cf50c6e17e842507f50bb63058aee85d711441d383a904aa14741bd80f285d3160c2bd42e784de11740df83a70a4e15ea159c26f0dbd0a8612b815b04e608940dac1b502e1072618d831d0831071e0e4821d038d06de25f85a909dd068e1f185de833b0a4417c40df866e30b204dc0131ddd01fe05783b080f70cbc76f4071806a2fa2036c091035d01ae5fb8145188100ee01d8c4480c7083c057403b97422edc5bf806d004200e402c8417080a) (q (ReplayFast.packedGroup 6 0xc4407589fd0106234a0dcc4c10d5600c46028047035613941528071174e0d9417989f08357179425b85590b4a17440d583b51746179c28d41ab8bce146c62b4047806201e46028071080610441c38047037206ac14589ed07d2280a145c071037206ac160834305150b0616089f707ce27d2160c3e907ca287a145ca0d07d227ba0dcc3db07b227b44fa834313dd06ae03885e3035606e414589f307ca28641a18a088517178c2b289f907ca28841a18a0e837328142b289fe835712dc2f3851b0bc6315c3738044808f0d7426086c28063301403884030bc61044023832703560d741bf8031037200ac18889ed0f4a281414583e907b61a7c50189ff0dea15941be82c109821aaa1bec5e70bca042c256836189ee1242160c5e318b63e242ce855d17f506e60188047035630141938ba703720d740388b6b05822e7a0dcc3270a160a2418785e9037100c6018804685833a1438941ab808e06ac018c327189a00c45f485e9188d08d60158f828357011c0d5830f062208d4144c07116d62e8c013852b0e3e2e9211ac311061e0c9c038823505ea27c41448b8f174e2e7c5b585bd007e0b0217ac2a505e508d638b84b3174506ae0238c05054a01c44f689fd0356142c17941ab835630142f18a0500e227b411a8547046f280c1f58603140108d60238c0500e227b419382a505e606e660a87a50bce179411a8237021612b424884d509a2077c6018c6d0372274a0d5cc050bc628143d2807113da0a942f385e502160bbc256849109f218045014047980a0a940388bcb06c227b40d5804713fa0bc403889ed0bc607645eb854714060fac26f41ab97960d846028071080610441c38ea505ea06ac5e7436186222e3217ac5d10bc627b45018a0507b627fc373856517b106ae26086ab1719011e6028bcb05ea011c5e685e5035615642d285d1179e0ed45c641ab97960a9403885e70bca08b411b810b17ae06ac4e38123001612445b782f3171a39142678bd485eb08b42018237082212cc25b8ec717a62f5c1c3830f13fa152c4e4404797860a94038822d046e042c1dc8ea5008e12dc2568ec717ae0bbc4e3404787720a942f385e50816104402383ad17b20e342da87a913e6286c09ecf6d0921011e09e838f008e2efc2668e97178104f61dc8ea5054a179c2f2840b08220bd41d78e97178204f47758bcf0d0e1c141be413d8bce17942688491027a1e9c2e2836117ad0bd63d489f3092213441774047877217942f1838b071e2efc74b8bc1008e0bd415586a90d0e06cc38285a306fa13445e742f59796179c2f285e3065a2f5426b84910b321e8c27f82f48b6712dc2d9459b83423a942af44df9dfe30a20e8c5e50bc6137c0e8859a938f27c42a589c6985327ac30189e68e2f00c438b4c1f828e3dba2d9c5e5064e3a942ac413b93f21e8c248860109ea27da038c2bb0b6604ec0388c1f05920b0c60e4c1f96f20af45ba4071857616cc09d807116ee306416a8c2e980b105420183208b6710542018035064101c67c58f6b0b420aec2d98c21027610542018071064916ce7b582e11f190e862d285e50bc6307c2d983a1185516ce2d285b30b5230147878c289f1b00d460e4f8b9ed600d45ba4f6b9ed60b4c16d8b789ed716847b58b7c8b43042c25685a09ed70b546214c178bca178c26e8c1689c3009c37d43a58bce179413f84e083b70e940ed4e859d0a3daa0edc5e50bc6137c0ed85a29f1317942f184df0b313e1e2f285e30b9e0e82787c5e51e1d0e8626e83a10b313dae24c82db1ed507662f281a10baa0762787c1a103b104f62f285e30b32166c1c581b3027a3baa2d0c5e70bca09fc78742c18b420b027c2c32d17753c6e2d98f1b1edd3e0e18a8ed697c302fc5f04c178742168a098c059026116b62e085ad182d3bee5fc8047185d3966187849f1cb20d42160c49905823bea277c4c309dd1b8e21b86e3070d3e0612d823d02fa09cc07786928e6b114c13385210a3e194c39a4f7f81063b4c7484f7d81423b340f78ede8abb06cc2ae47fd8f561ff4411439f8daa0e7a775c4cd1dd53dee7bd858d0b0e2cc27bdcad50b0a2b6a65dc053197505060a08cc69ef317a46614401881e10041bf4f779eee32fc66e814119993dde7bb814d028e37027bbcdcf028638027bac43706fd3c0e0078f0299fb33e42f48cfc9bc310742208de11bad39be21883d91cdd3dce2a78f6901e13dc610b8f6907253db627c82ee9aa301a41bd453f9aa214fa733c20f1ccd3ab62268eac8137083c04d4b6984c22da26f3c2471bcd0a8633a82a086f3097c1bc4f6584c629927b1cce505a633da151c4b505453d8612d839289c313842484e0582a2050c7024f5f99a60b0466a4e1d9c3a0b0c7104f4d9e9233947a68cf69ebb103c20083829eb3155c1c34f5785e609f414984909ea7094409b4f5185b638e27a4cf491c7e0b0c7254f4d858233b27a4c2cf05b638d2286c13b0536143425a81ac895312a425681a89e8f0f341e28b088b17092c2c5448988f612227a2c72710353d064a085ab11793cfe13289ba891b11fc246851a972f11dc5cb4b2f87aa0f141e98b2e9e7b00f45d84f3b95f628fc2d589109e7309945374f379c8e394c1678cf097232e4401d4dff89620a6a6dfc64b01e132ce6df8f311bfe05140a88cb29e6336fc0a98149196537fe65a814b1b71) (ReplayFast.packedGroup 6 0xaf4678422d84fe09f411682c905aa38d2116c27f04fa38e41618e4683b713fc17741d18866379209dc13b04fe09f40e841d985b639ea00bc01b0026002c00b8341068a218a0e8c1cd19c20b1467141cd85a20afc675413b85b204ea0dbc27f050638c20d0c6430d960da20cfc467027b178c22b8e7e827709fc13e82df059a38ca083c4570df1015e0e6805680e3021c04088d680a3272c04188cc809b126c276403d893e08d2018c32f1f0900b61f28468804f00d40168473004e00b42d08051180a00c4610830f007a179c2f184d90a5100f65da8bfb18b205bc1988a848063009c026805100e2041c5f984c3029600f436486fd0dea1a9401881b3005a168460280710bc627b450282f90772305c1d08c2b140615bc1f189fe820f0144013804d00e2138474686ff0d92041c0a98bf1027a067a083c071009a009c02884e11d1a1bfc364802d0b420744279402780a2009c1448c2506222e8a013cc05004e04ec6124027805a168460280270276315a013c04d004e00b42d08051020e0be460285e30932196434f8e8d0dea1bfc0d08a05051212640d0802d009a01c40db8bff098600f427786a50366159c60b8044836f12640d0802d009a01c408583a5096e318c0db80451f0e076c5f08c10834300b40268c0500e2054c09d8c11027a3e1c6318045097e16a42744107805a16840268c0500e227b409d8c5702963a545ff402d980a00b4083813b1869041e0168c19020e30c424c8051009a0bcc13a8c0500e2179c2f1830f09c220d44f6869f1d1a054c0a586ff18122fd409e82a9187630e428284bd1cd6125a083c02d183201440ec8c35061e01340138071093e3b5c34f86f5095a09d42f385e50216046c387800b0922134426a8107187a2fd461d8c1f03423022026c02d009a16845bb41d9805a168460c84ad00a2301403885e70bca178c085852b172a30e4188822d0922134427b8c1b18790136016804d16ed06ae1988bae809b3014026813b1701067e2f48c02809b067c13f805100e2179c2f2810b16fa2e0c5ba84d9092212dc5c281ab16d612543508e8d0dfe13a42618b71009a15d20d5c5a90b7616f45c38b7b1f0e2dca0cfc05100e22df45ba8b6b0d421a8c3168b6d066206e2083c4bb099e134426a8c39187a2fd42828537020e184209ec5e5096e0c9c0cf4051980a014409d8c4680a304f40168c2f0b42310c13f8c1d0bce10542f282390816100c08584b7064e0e9476d8491097601440cfc1d90b3501466278bf90932302c0a48f1b16f100b60d58b99180a00b402881ab0516310c1528c4d0276311c24c84c104ee01c42f385e3046a3a3437f82ad025e067c60581490b7a2fe424b82a918950ab624c82351d1a1bfc7518315189a100c2088bcb070e0d94523885d0a2211d42a284e8854b18c4605815316f10a2e602813b095a06ac0288c05054a01c42f385e50216311c2978c4b098a1414145849109a213546278bf91df62e64083849f04ee178c18a82350d3e3b543088eeb1e8614dc2b1856b187e31342e88b488517002c38741ab835614bc028828b061e0c44602813b17450a2e1458051180a01c45cf8b89093213042f1832f008e2cf435686870c5a1c141a4860709d10a2e0288043176a178c2f381ab0552014402180710d4208dc34f8ed505150aa626d85288517169403885e50bc60744775838b05160dcc2d6428b8b4a3c3c2db8bbc8513301409d4237898212646cf41d18b4a2fec2db85c118063c3c5f8404380860cbc35f41ab980a06ac0e8813b18bd08b641d886d09fe180443341d1835601440168c0500e2179c2f2810b093e0c3c5c180271dae1a7c7468ed50dfe07442568237065e2eea0e8cb83054a178c62c82f30982054c0a586f316420ab46098c010b4a15940e88c6a8357301409d8533065a01c42f385e50bc6042c25681ab051212420d5c32d00e2178c27b84f5164e1804592405180e2179c2f285e3021630740288c21095a08b4612852b184e0cb4144849109a213dc0d58c2a8513210444184ff0c0221fa11bcb1d10b60d82116c051184212b460e807117560cbc11b86ad0c5a08b211bc0430bce17942f1854105560aa42be8bf3097613241c58c271dce30ac42084ff0b31014660e8c0500e201445d580470d5a18b409d8c25045b2e4c0dcc313069504ee2f3813a835717c45934051983a0cbc5d5404780860cbc35b402d805a30142f3804702763092023c02d183a30140388047006227b2023c2f5095a01c4085805080630c4c5c9402d980a01c42f385e50216011c01684ad00620c3c4f687a506c100c601684ad008e00c403c813d03563a940ec8c0b018a2de20d5c5e50ab217442e98c3f0192302a09ec5e9189900b60238031005a301415280710bc604f4621830f13da28141778601046d04f624f84c109da1bfc74686fb046a2e62023cc050bce011c623813b8966146a028c5e70bca178c09d84ff09ee12443d986010f5d011e0188079054a01c42f385e50216011c75281ab096e16cc2d2805103720d8c4f887a7027906e62f385e518a213d427f87a30921014620a840b080610442608051076a104a0d5c03100f2011c7528c05054a01c41168ba706ca0bc44f84047806230140388047035606e41168ba706ca27c43d3828b0512315a145c5e70bca042c2598361173d08b603c822d0806))) (q (ReplayFast.packedGroup 6 0xb8427886250c4607947468ed50e0a1a840238e431c9a00d42398ded1c1a130c02640259cae35b40328cfb007a37b40128d3906260164082411988b216141d4403d806a390c69c82d5007a15dc278410582c218bc08c40659cae041472e8cfb00ca11cc7068143028e37b471686310bd2398a082ce5700d637b401a8e4319f60b4c0a584e11c1a1a7c2398ed5008e3932035c15119f50196726803f059214c472f806b1ada34e40dc80210d7e0c4c02c86c11c8618a401a806502c237b2038c2c70d5e011a035c06b1ada0cbc726406b865a0cc46b240519e521a52021c65d006d00ee038805080373d1c00d4031800e3c22017c02f006234d41878d2e80630c4c18a8e38805f395469b83111c81006e58583c11621005e08284a5005e1b32009c7311ec1002e0058123002e06dc23384650279002e005803b06ca005a005c00b06e6005a005c1b708ce119409e800b1cfe006c00980308037204c30288828017006c0058101012209fc13e806b0eae21c40418ba9178e2f145e48043171504f600982330279067e22b83a8824309b474d411784963a4206fc2c705c23382018c0df0062312c19b8bb281bf004c13f8c39035630ba035c01304fe2ee45d680df1891004e1b980170202004a01dc1b707ce0ab401d88328027004c1b980170a5a0742009c01306e6005c3e5881301fe1dfc290864d0c820d2a01dc6011059004e1b98017036e004c01d82ad07c20f9c302886d114622543cc831b110500ee1b980ff002d004e035847d0026002c13e852d0a5e15d4090803b06fe045c189830f1a62348c0a28d18822f002c23e8121002615d4297827f04fa1eec08b865d05e620ea08bc37304fe09f408b816107020514691819f1a490e061b9827f04fa34c4699819f857a396201dc373002e06dc01d819e86ff1e9428a879a80d70dcc00b81b708fa004c005852d0a5e15d41bf87a5024200dc035819e86ff06dc13e8b91033d0df64c98f6086e7048c1b2c6030c1e20ca1a5c7470f7216ac40542ef818a35d2116c42304590b3e1678ce282db3a44041816c8247183c09142c1879a118c35e8e908507190474841db84de36da09dc3e905dd048e091877f04de117407c860b105a006c00981d68247048c09d82c08247076c40981230c1620b41a580ed0506207c1dc84211026110c091845f07da026c23187f70dd21cc43934363831614820edc60b105a04ec1dc8362827709fc13e813b03b620121b1c7e301da204c091834b1032152c141881f010e37821a5c0ed04fe006c00983e907ba2014058881f054e028c6d942c3810e3df2116c4630d7a379a0c5c64b08c5048e09182c3045a0d2c1608747084609b46db8e17103e1f2c3bf82651ee1048e161822d06960634242847d0036004c005874710261fdc1a28805010207bc047860b1eb61e7c0918211105a13fc0c5434b86961fdc3f18813068a201404d82c086970d2c161822d0e8d0d2e3dc879f049609fc13e81f710260d14402860b08c220b427f82ef07c60fa440f8819014a3dfa161c2c310150d2629082fd00d20d0c1bd42f184b209ca066cf070c320daa00bc7ad104e090c1b188a905e20334445838d002e18e434b8272802f005c13f827d0692213c27f82f286930f3c02980d2819b209c1788243002e37ec06687650b4e153a066c82706c622a46fd82f10f5a005c009827d01b210e445785e31cfe10fc22e84590f1e226405180cd00a6213c1f48dde85b70b6c70e8cda850709fc00d801305060a3422c8585015e0eda178c2590fb50aa60ad828180d21cca116c28104fa10ec1904017802e1d94116827f04fa209c3068dfb115222bc1548349109e0b6c2e780950205005e1b9882705e210e4445840307fa3b2411684e504fe09f400b887b05de0f8c44c80fb06361e3a00bc87b05e2100c1fe8ec90876213c00b843911160a1c245847d04fa0d2c28d8e3c85e301e41788079104e006c009827d05060d941c3837306fa0f742ea85c70fda22640ff88af012a1e3c05880a30fb621ec0348d4886930d241f482a88637114406b835506363d821bec27d050610e47ac422d845a1eb2178c88b010e0df2116c27f04fa08b4178436584fa0a0c1c042a980f209f41a48081070a155c3f6422d86e60aa403c847d00160d942e885d7071a08b4029884f07d2222c04387ed024206b2116c5d70ba209f466f822d19a50d96154827d06fe339c1c68cdb0baa340c116c36511160fa41ee884f045a22621bfc27f04fa014c179884e855309fc13e837305520dfc71b8cef018a014c710884f0baa0fa4727836511150dfe13f85d706fe33541c6cdfb104d0dfe2eb85d104fe09f406280531c4a3864427836507d2222a178c13b05e2213a1bec7ed04a203aa1b9c8a906c718344134361830609b475742db9ebe0b3c16d8e18855304ec154884e869714543e143498106222a193c1e90bb5064e28a819285eb09b473342c38686204a160c60b105906de13f827d05e206da156c6050c1a22ca154c27f04fa0bc20dbc13b100a04ec420813b036e181442b41b78276115c37c84691076106c21a843105fa1d34423860d01aa214c0db884d08920d5430b863f0af50a962af85e0851711541d7428988aa11a211ccf49059a0b8c16c8e36846b0afc1658ce6845b0a9c43d41b788b206da09dc13b04fe09f41168ce519da) (q (ReplayFast.packedGroup 6 0x314c390841304b6104430787fc8827203c3e387b70fe60eee0ad806904ca3b84290437d86fa01fe37c84330d69006600c807f01fe1dea004c50f001200660eb8364801311fc004837d07d60f9c7a583228023143c08680110032040407d83650776102c21d832508121c840578413101e1f1c3f98069025202846a344138776090c12d8207082309cc34987310c1e0e861d087d68817102c208860f0a2a201a205c40b0f7d104630787b68817145443043bb8ef60ede307878a876b0cc40b787ce875f040403643a190ee14843c541d7802200640eb8102812308f4048437d88be0434085810100da0e843db837d0f3a145468f8d29028631da1d2c06117da16aa15bc2b70e850e86403806d10c10e1612c825b0ee10df63db874300c2201a0ebc1d705650d961b288aa86e70e944148601105d00b6218802c866f0cdc1b9882286cb183c301882e86c3195c68d83a880f70b2403d41898b0206240f042d388123b3a150c42b05fa0fea05ac007000602d211acd89017233620e2c23d038906ae1dd81aa83b30b4c0ec41cd841e0d82013c02717dd06d612f81b48377097c0dd41c384c6070a06ec69b0541005606e8014838b095c74041af83d23cc20d4c2610389069e0c4815c822309445e840b184b63cfa048c25b1e421c9a036c06d034e0f8404881cd03520854088409180da069c1f083d9016202420d3c06d035e01fc11a81a7012311fc0048019091e042c0488c40846b01fc0d7806d022206a40e6c28d0749044623f80090032123c2ad808f1cde0d9408841a787420e9203fc07f035e069c113806d1b6e073430287c4839b01fc0d781a7044e01b422a82b70c0a36dc37c8869091a1ec428a8061040e34b20d7c1cd00da0adc058807f041e06bc22a80110032076c05781dd9a0e11a20e6c06d056e02c403f820f0b0a06be0f484550c0a200437c825710d2162c3e240b180da0e94146821880e30cbc038406d856e01b407f8011003202c40d781e9041607cc0ee87fe835f0904306889b0f22066612d837c822308d46c7406d8332115c39080ff070a01fc0048019021601b411383a702220f9c04883ae822300442438e930ac2115c23f80090032042c23484311dee024408881ad0b9a0be40e688490f0208dc42141118022121c749810d021617242e282f9039a32cc3d0406d80fe115c243847f0012004400c81110216069c036810708d210c477b8091035e174c17c8e93039a21243c0883d10860c6c41b406d834e002400c811102160f9c2ea806c875f173c2e381ac833318140cc82070f61066615b8241075e03fc0cc860506fa1e521d7c605113d0e96302860d11610ade15b83a4874310c41ec86dc856f0ebc243810d0022006403f83a1086603fc39b86050ed60bd422b873f015e11a439d80a107c20fac3ae8749056e1d4c03482a71a950e863a780ff076a1cdc00880190c0a0e843b580af08ae11a41ff84310eb21d4c18d8d9b0eb90ed639b83e707c21d643ae831b0ea50ebe3078760874b18343b343a18c1e18143b081e50ed50e3e2238ecc871b02847bf438584b6095c3bb437f87b20dfa1c0c3d11efd0dce307860d114908d61b982350fcd06a60d487df03fe1fca1b2c3650fce151c3f743658a92152c446423581021d62119c5150d1d066612d825d0f2901fe080807f06e601fc080823301021f9c3f0843107ce1b7411a407f820203fc0cc807f04671d643a1843107ce181436e876a80ff040407f8199046601fc40a877b0a9e18fc39883e706fe0d9440d81e5072609a4417407f81fe01fc3c2843107ce181436e879486ff10c4144407f84b603fc302842f1ee201fc44f88850697115c123c43107ce11a203fc011003211541f0846907fe10c444881e50b0a01fa119c7e70fc21dd421883e70a9e18fc3988f6105121fa20ccc47f091e0d742af80190012023c243801103321cf43a1873704b6109c2a582330c0a1d743b583e103ca16140dc80af069506660cc87e10eea3a7431f8731048e1f7c76684510fc9091e0f282358c0a1fc20ccc54b1e0e190434a847f091e0d742af8011003206640578d77048e028411a877a848f091c3f9877703fe12820ccc4291e0e190c3658dd70c7e1cc40f2819910361dec41783e11de6365c0608ca083333c1c3208695048e07fc0cc821d04e50dce04180870e790d967a287f285070a0c32641e388b23c5a0d4c1ef03e61f820d3c0090032044408581a9034e155c04841dd890e0434247811103ba078c136859886973a641d943378c1e182c414431981523af211cc593055908d60f58f32818b08d46558da7018a35ca11ac235193202fc6c34235817602e466b41cd84723d340e6823519c10c56769854e861f109c2fe42e984fa18fa173c5930b1e00f2119cdd704660e4a156c459075109fe76f80f084fb1cc429040cd9aa21482044c4290112033211bc0a31d0508ce365864e83cb161c23641d18646049401b41b987d606de27f85d883570d542208396827b111c6df84628017002c2a6412380163cba082c00b05cd02a6005887280d7002c17440658016128a02cc00b015101360058318808f002c773403d8016124200ec00b0039009672b80251cbe14c472e803d00d637b401a8e4319f634e4169814b02a6383471684731ece18c47268e651cc616a411b403d99f6397472b8d6d1a72) (ReplayFast.packedGroup 6 0x440d080f110a203fc3c9836f08aa0ba21b7c89d07360eda0d0c10101fe0fd40d086dd08210686008843108660dbc42f81a10ea10fd61dc83e107ce0fd421f44118202181407f80f110aa10e41e783c9082110e63cb876d03420edc208c89306fe22821fac3b7110e0684208436f81e210c42198839079e217a18ac4ab0a650ba637c8864802303fc080843908ae0fd4008836f01e211a41bf83ff05d20c541e7860d081604642c2852707620eb40258e98862b1f4c437847f0f0d0ba607888450f0620fc3e6874b05d23a72008c0f108fa03fc0088315090a21141e0884a862b0dbc21c85ef062a10fa008c43906de115c0084485879e0f24443446583620d7c232447f8682069223ec43908ae0dbc7a7443981fe03c430288550f2e220412d8341034a1f721cdc3c907ae22721b7c4390c0a0e6c45083b9076e0dba208c3b70ebd0fd612c825b0ee50e6e21c839b07720fd41db80ff08210e6e080843907720f9c215839b110e06843af439b87ce115c390810108720ee407883b7087e02542e7835f07350ad61b282b487370edc21f80950ac209ec13b827908fa1d043aa81f3014a112460386d5073511f60788277034221143fd886f03e60d0470f443f887e1ce2232c527033d10e61ec83e108721194080860d0ed111961dc81a088731834447440b88721da21dbc44d0742025c7b0436f81fe1e5a19dc24103fe169c10b41a580d20692078c0ff076e0dbc078841106750dbe0788457005a1e1c080873908520cec13a827b1d3a0684041864307821b2c3c4840b06dd0ede07f80f1076e1e5a21fc1a10f0d10e644781a184ea09ec214808303423a72209c18307111046306879287eb183444e43b78c0a0cea1d7c3650da60e5a1c2cedd0bd90cee07881b981fe1df20d2c27704f2114419d80f281e30ebc0d281b9062a10c4234840908ae03c42158ecf10d503c60d281b9075e0c54218846908ae2284051843f01e2096c418431581ae09ec13c8315070a221c3af84270af618fc30b845110e90e1606b827b04f21134051838511261d6c21784390c2e03c4447863f04c207942324385889a035c13d827907820c3c2094315886a11a421f84571126228441884270146096c07841b9834a06e405183af10ea0e143ea41b988a60ebc13480f10856106c234840903723b3c30288088373114c13480f1084e0eda0d2c3af08aa11a421a841b07fe0dfc1c581b9034a11441fa875510de21f4208808307a207ec0508314834b035c13d82790c2e0fec31f86551d9a119414681a5111e180444941a584f609e430b863f0af61da41e881a4837311541d780d704f609e40dc83f50c2e0fec31f86551d9a11942c683b101323bcc449857b0ed911963a0857b0ff506e622a83af04ea09ec6db858504aa0ec404c80f108a220443aa886f1d3a020c32186cb03720dba078c0d704f609e41fd865501e110e606b827b04f211341e585fd08271b4c1d0441190ea0a343fc41b98a8606e2205c5430b0a06e21fac45108a622021dbc605102d0ed612a8392875f0fac1ef83e5075e04cc1da83b9089a0e8436c86551ec2205c06b827b04f20c3a1dac3b904ea09ec443889d0a8e109c1b343af87ca0f7c1dc86d3075e0fd41d08427110d0ebe1f283df07d60ebc228844d10e90ebe36983b901ae0e84443889d034b09d413d82790a8e069430d43a184f609dc0518396870b09e406b838508a209ec2fe842b08360c3c034827708d2102422b85210ca2187c19f851f10d63b3c44943858c9a14821b6c36d07ee0dc21bec7290c1e1ca4301860b16350dce1f0828886cb09e413d85fc866f13fc17c431983de07cc5574187830e2afc2a58b5e8377090c12d81f303761f42173c0ff130d0ade25785070079002600483188503002417341d780123d5a091c0090a79002e004800a821b0024091410580120412054c009015101ae004806a80cb0024032405980120162026c0090099042e0048690807b002401e401d80120072076c26d0271006628f82a8802310d4234400980121e7400883af0f550046004860f0f39002600887bd0012043400c837301da0cdc6b0852f0662385200cc0110f6a1ef408685310a5a075c08582810a3e1f1400c81bf00d21dba00cc0110f7a14b40eb810b0a62043400c81511abd0a0666781511c21042e086810b006e353c1988dc283af14b429880110f6a042c15b828102de00dc0eb8df2856f006408583730296050c2988d5680330024086810b191631f463f85310a5a0a02008c019002214b40df80ff06c9004600c8009021a042c07f80fb1eee00441b2401980320024086810b1eee07a4076852f066e0dcc70a8d6106620adc4074373801203b4297833706e6050c64583b51a090dce086810b1b8235641da8df6866f04340858e07006e050c67a40198a62042c08681af0a5a006400482b7101e1f1c0ad82650a4201a4126864d0ca2199c339816502e20a060a28280856f0e1411f82730d261cc430783af07410a060a18d0119e60ed464441d78216052c63e83b5198103b6086810b00db374c0368e0f028633fa036c151028a333200cc0190ef604041db40198ef601b41db401181fe025415981d71ea90026004833706e603fc080806d08ae203c3e387b70ef6104c0ad826d1cc20a02004c50f00220adc1278009003203b41be83650816))))) (q (q (q (ReplayFast.packedGroup 6 0x187c34184ff067a05ac568858d0bb2150c30a8a4082d7099406b84bb014214f404584b7049207bc0be81c102d6172a29ec53d12250f5623186e90e62148428543178c062b42175c1a9084213dc22c858502320c5c22383d50a420bac39886e908c60f34174852503c62bd21eacdb704aa0a3456380a1027a0f341adc11915fe0ba429281e2862f36dc11781190b0a0a34210897312c60ba4292854112ea078c4bb83cd08c61bac33c865b07aa0d6c01e84fb0bb20f8c4b88287062e14544a043d58a8613a44ae8249010e07bc73e41a9884213dc22f84c906fa1334132828d0a921534050813d07aa3bb4582844708be0df4146854d1d9a193c341845905d615840d48f53097d15363058ace8a9313dc38145459d9a2b122a0c443088e25d229eca410a6f1454282c24d0b56018432286690e3513de30780fb09ee14140ed850b8c062c1a282c4f70a0a076c301891303262902283c60314f514160ed84ba89f3180c58744f7898a133427b83d51222064c51f44f78886108423186eb0c8213c63058f3a89df182c58644ed8c1624421fcc54b03de05f404383f889d306142aa803c89c3092478044d988b20a341b0427b879a09ea1d9c4731ece073c1d944d59d9a29aa1d8c4d50761050601b814119ae050c6fe4141829a050226ac62707590a9634e82a489a3364c67880b91b6913363058afa8993182c4be44c58c162c12261c60b14f112fe3058aae8977180c57e44b78c062ac216bc2e305ae338a259c3d30279078e00581e285d70bf403482ea895b3c2c76841e387ba16142ec84ff03c512ae22c872083c70f741ab84590b0a078c252c2ad094739e41d6449b88461074485449987ba3c94079c3dd0b1203ca18cc55f0bb1081624c8319040a2b3a24cc319041607fc5504205840a2a7224bc497155e152c58644978a92151c554449583f62742209c20f082512461ff871485730ae401e431983f60c621b5c54706d50b3e6ec81d9059e38ca247c25d04ce3d92246c55f09ea1762079c357001603cc14b8f7486b70d6c0ae448b82520702243c60312fd121628e82a888ff181450e447d8a422c0223ac60b1625005e12e825b134900460088016800300440004445802216ba21fc01108e910e600886f6882300442d8440b8c0a2a521fdc25b04b225521fac4270a963c9a1d2c26101420e7e0418f72873710cc1f586dc866f0a441f4833686f710bc10b436585220fcc7ae433f8c06183c58a42b588a22d3a13dc0a1027909e62c1819e84ef14541d24275888a0d0c17e852100d2147c1bd41c795723b320d2c6350cda095c0948dc8834310dc14c86e480df155c77240118022183c03781c7002101be03781a50022180c418406f834a00440378441088e110c1fa877c80df069413a806f0022108c06a827b04f20fec32a877d0342204213ac1db103a01bc06a801108460d9435d81bf0a3a02542b0827508c2102c1cd41b99d860aca0bcc00b0bb613ec0bc803c834b183c00840f38b1215fc01e401180222094079841081f30a6404740f3802221e407c826f08ba209430683a7114e15842c280f3112d03e6008878d10f20044037842f01aa09ec13c84510bfa193429087d881e71124771806f085e035413d827704f20e7a037c1a5002220940d2801100de1834453406f8022069403780f3111203e41e0889681f3069400881b901f222b20dcc011034a03cc4448427037210fc3c641b9802206940dc40f3802206943b182b5034a004443c81a5002203cc03487d881e700440d28763104a0cfc12d87c1049a11444c980f28823181445643b7806a32ca1cdc3c510e90696301806f07360f541e283b70f2e1e4c3c4858503490ede30183b700de0f54208860f1055104603783c504de36dc307881c87eb09bc6db88748737183c223842101ae0d943268831078a3b341cd881c834314843e4406f80de180c0d0806e867f00447a984108343004407cc605104901be03781a080b31164137805901f106860d0860f038f182c41541a18022229c306882480df071c0d0801107ea10e4412881d084209ec13b82790b0a046404a88110f9214743be844300d2035c037833e887300443078439112d10fe06b801104ee09e408c88790fb21474228806906ca1aec19f4439802203ec3c6811910f21f6428e82a90f8110460ff87ea881709dc13c844306710fd600888ad076f183c41843a180f22f42174c5270231071e00882e90ec5069630786030efa025441841a1838e068405180a5034a1ce43a0860b0ed2385c301876c834b03ec0e381a10146183c3be41a1838e0684174860f03490ba630787448343110406b84210341071e00887630022071c15ac0fb0f19071e00883b7104906e607d8762834b03ec3be40f18252071a008c01103720694008881d089a03c440183c907421b6432a839304ca1f2213ac27b04ee0ad20d2c011034a0f8441583d9102e109c1dc827b04ea151c1b386cf0c9204042bd8744834b004417480ff0efa20443e4826503490e6e14687f485d3004417488310736041c404439b802203c4401834110210ba6008827b04f20e6c404810101fe1d14174877d085a114c30b863f0af60dfc40b43af88620dca1cdc43305110dbe181803c85d303543a241a184f609dc1d740118c1a00441dc81a101e2214407f81010f260dbc1bf840a8023) (ReplayFast.packedGroup 6 0x6f407e436b95320144571401d86460c9414c830500390d8e0ad8a8e86a72da438e8ef8856b113415a434987823dfa1a3c17d06f217ec2f886830b850d0e01b83131b9d07860f0852086730ef436b8398814f15a40fc80a71d5a3a24078430b84da3ad435384db0bfd0c1e51e8061121d0bfe11481e685eb0d541b542eb889235ba14fc259053d02262a580888557147409042a18caa0a8214fc1f104e509e6293827883d70d0414f405184b207ac0be8051039907be71d8e5305b233ca0d4c585033d05e617880fb084206dc0d4830702f205ac0f7844105fe0c2c39886e90c9e187432682eb078a0bc423180d708823d4c19c83550356183c187832915e506a60db82ff02f206a4130816b03de1104185864d01ae05f430782490b9629bc0ad8a348353183c562417982d606dc0f782f50412117c70b872103be1c442c382ff080e0ff418385270a4a108415587310dd21a4c32786390c9a04cc1e2844105ea118c0bc839100f2021c0d483398c1e2bd20d4c2f500160e0c1f4844504b606a20bcc1e903fe05e42d08af485e3183c178432783e637a42b342f1836e082438182f51c2e02547718561158a29bc17889df0ce21a0c2b3430b9ec21512183c60f15490bfe307897285eb183c26641ef8c1e2bda03ec1ef00fa085a178c1bf0a3a29bc51a857513bd0bae05280a312cd0a5623b829485573d8479c8392852b149c00442759ed2045a104c60f0411064e0c9863e841306dc25d41e19cda073611f82f0836f183c01141938da21c2a09dc51d0ae904de38882f509b60732072c56101e101f60408ed280d7145401fc24d0411008e01180fb01ca008c0df852502d600fc70b809503720acc2a98307013201ac2b0845d01b6178c20f845f00fa11041e2813708c60d0c53889090a6e28da09bc4fb0dd21bac3688641073a0e641a98419087a04dc1538193052a04ea0c9ca330b56241209bc275121101f64868b01032628ea01fc02302d6107c47d83b308860d0c23186eb0c8203ec278402382d6039438181b703c2117c19c81df016616b41e28441083e008c4ba82fd0686118c37486d1007e0a9c4b88bdd1b6a185c1f4835512ed00fe12881ab026e25da011c3c5083e0d24130813d06860f5453880230ac23a7c1f88aff06a6168a011c41f078a098409e83d509fe0d0c40687270c9e187431c86510ce619340998667068e035c22083630a4a149c2d48aff06aa3a7c0d5830f0ae20bfc18583670046150c1934023819e0344011807d007e0bac155436389fe17e4299850f172e28dc07689e1049a056c0fb81290aea1c6c0b280d11b4a013c5d84349883e29942cc8ac68673166c0f0c4f71596182c5898979071e19544bc844701ae117c580836305420ee400d835308d506de0b580e50b5e06dc2d683c50882107c0f0897512ba258c4a7834302fa118c3748635091624ca0f0c3c5083e07841a18f0d0279078606b8a71154e2b1c132872702fa19347948a36836f16bc1e28441083e166c2c387110a3a149429381e112ea257417e834308c61ba437586b902660ce42d082a712ee06dc4b841e1878a110420f80a30b620bf41a1834903c2118c37486b90da20ce438582a714e629b40dbc00b07d206da2d8c0a3083e29c4553826507260d1c3268ae7026613fc2d08aff0b53002c2d441e181ae110420f82fd0686118c37486b903c1166e1e2841f09860ecc2cd84c88b5f25e427b80b3159602845808a75068601a46a645ad814a028c4b145a987d217621b1c541083e25e45808a7506860d8a0efc18304da161c388809b041e1494293817907da077a27bc60b16261c4428e897916020d2453a40e581ca03ec0b584f68b470fa423544f7867e121c30184f701460f1420f813d0b03099453d40e582d6378c20f85930afe0cfc030824b078a039432086eb0b0116862a58f2c8b3b117c1be459b8146166613283430279122e12f848a847b08f408a8f0504420652245c1f709151576043855c87230f1478a41e186720e4430b41df8bbe07840ef84f517bd164e301860f14811626307857e8b0313dc23144878c1e121a2bfc603122515f61008efc8967111c25945778d1619d22bac25f18d108262d5806104110d26223834889670f341614347868e12ca2b7c1f7019d159e0fb80f08acb3a8c21f44db89b62f7a1e9c3d3079a29f21d9c60f098906960f881a480930ecc02441e385d2078a2b1c3a30565157e0f58f8081bb08fc06e455d878a37822adc25904b625422a4c25904b625621adc25904ba096c4ad416b8c1e05ac1ad844587aa2bcc1a28ae487ab0d1c1a18ae686b705ac22283d507c613fc1ad8a6f12e62bcc290864f0c72118425d828d0b0a04641748ac50bbe176429280a103d2078c27480cf15ea021c552435b89fe0f8c2a0834312ea1184285835b051a161408c82e9158e176429284e905862a9a29ec0811ee511160b5844503b612ec0ed84f78686142a222c16b07ab0f54266417182e60cc40b843d58686131219ec5d90b1a0842175c4450d6109d62d58a3682d7183c0b584f714de253c20f84c30c0629ec14681191b6e0ba4532852504aa02840f1813d079a29ca0b5c60f02d506a60ff823d04e505ae27b81a905d6376c243816b0a1507063018af082d7108425d83d5079a0f4c1dc852100d209d427c82fd0c9a19443278af10e4a)) (q (ReplayFast.packedGroup 6 0x14b425d8140801300140148249001228f453b897b022a056c06b826502ca2f9c332817d0cda2b341368b0300d23be428e8ebd1d361654007c59107fa102402683248013092400280290c1a002425d800f04b2010c4a38ba1011e09cc146869300262952007ca29152e045402240098c1a00140148009152e003c4ab4029856602540a98e6900523d9c25d806c811f28c4094808f02ba14cc70084f501da3942047c52f0cae01b2021c0050976045401b808f04da010c074cc531d35023e00284bb1b9e01141094009800a14b428c85170012023c4a38a311742024608c809114a9023e124811500f7056c038c1650cce11aa007c52d0e22003c5344045806e373c0ae80438a5e01c2007c52d023202445484005800a003c26f80e9023614bc298837d15823aec27f8043022a043c04781151d820df42e685151bee01ec743804481d30014560800f01d21cb408f847708f214a429940e981d23aec08a803700e2053c28a8ebe80e337c403684731bba01c46ac40e99d76091408a850f00f62be453b815b02ca19ac31080fb121e02041ea407b9d7e01ec12e8259153101ee215860500ef0cec07d892a801f001426f800f023614c403d800506fa2b0475d84ff022a01dc6e78149011f014c65a400f800a137c5608ebb001e01de08a824503fa2be453b897b1d52056c28a80d717ce05940c786690e55003e002807709be0df403d808f024a1cb40c8811d01ee003c29985db000603a42c68112811f001403d8ac109be3aec08a8cb3006e11cc047853e82271acc16d8148821f0534576407783da01da05bcac11b16090c52e814d022a09cc02981590d31027609780b6801f001456084df06fa003c089812505f20f8c1f4809d147a2be458882331615027652e8ebf0a2a090c6c582730d2a199c52e810f0139003e26f806d001e28f40a7c51515f1003e26f8a5d001e3afa03bcac109be01dc52e86051352035c1b54077947a091403b414d8c0a2cd203dc00503d201ea04ecd8b0486297413986950cce19e411e407b813a362c121807a821f05940438362813b28f453b843d163101ee13986930e62181436d8a9880ef28f453b8b19155a25ec5668ea902b6035c1a3402981d205045ef8477023d00360a18d84800b00347348153012a0acc0a78e970052053403b8e9704de036c2f18cb3023e047423c8005021e08ec07d8252805303a44da89e71382136c126815b04b2385c0df81ed073214740dc8c0d1a5a38a47118e2f19ba2f9c04e8029098201ea0a9c52d037d053e00682b3012a074c108414d936a145450041499486145458f4147828e05140a88cd0828f384c0a18d0281d303a40a3814902a633320a3ce0f028e33fa0a0c14102be05340a78cfe82bf33740a88e2e8283373c6f88153197d04be09782d703dd04be16882dd05be339a075c0a10abd03a67178cdd0296380205cccf31e6e0b2c67540b79ec633c2023ccf91cb6052c7054043818a10644f3400f822a0ae2006c00f001a010c08d80b909b621645d08047016d02e6021852f0236003400784ff09ea1c4408c81ed02be04e40d880b9140224ec50589d914320fc417e81ea817305047bb80b901d20584690814318e103a65248341149902e665a82c91b8d010e006800f0086049408f8191023a04bc23b800301d2136c42c820301720bcc16d85330a3a11c45d040b99d263a6417c83a307b6061c66f8d8f017236c2074c5db0b0a161c74981ed05e60b6c0af4043801a003c02184db0a7e0754630805709e2011e10181150686345a021c00d001e14cc29285270a3a06ec02b853f19660754239813917be03b408a8587031200dc2ed8047011e12d40fe804305e62bb205bcc0f15f10036108800d0a5e1c4410d400d8422003c1d4851d0a4a149c10d805709e20a3413685870e42040c05b840d001a04740978003006203ac29a82fe80af28b455b8a630552257a006c1030b0e06ec14681b30bc617bc1fb8473039e14d4006810f00ae03a418d84f7148629340ea80530682321227bc115006e11c40298c7d197a01c465b4471930629fc1548b2286370aec2d482f70baa0c6c01b84710626344468680b918dd11c60228df108e237e21fbc3f7057216a40058115148607540298c8c89e3292459d898d05522a221fbc2b9063704544a38a3d14aa293418d8a5085730ae401b43a9801e14ca15ccdd30626345468e814b18dd06ee4da893b13820aa4505415f9306035c0af415d8a66174c2e684f509f617e41d4822f0462101c204815d0571003e007852d04361c44108415f94862acc56b8a7f00a22bb2062c201040e2ab2007cb970a5a14c4396800f0e2204646be813901662fdc6d08daf1a2636746d58145136a279c49d89c113b2057c0b781ba801f14b4298872d09b6358c0078cb317be11cc062853f011e075408a8ab714c601a44af41d5928e0fdc514408f9b9a01c46e3400f89b630dc39685e3196603b429a81390bf200340078003011e03a428481d4895f12bc6dd851a89b72dfc4f3407580ea3ba2266ceef15d912ee092832288d71a540e6410b98a60c8c08583a6888b092c1c0443d92f6107e00c8b02883307fc4e643f780d229321f8c9c100d2282a1eac90f060e10b4073439d84ce34ea1ccc9cd02fa27620acc66302b10e0605081fb07010de61fb8396837b113c28f86470cda) (q (ReplayFast.packedGroup 6 0x2784563838f02271c742ba410f88be0df41468f530766183c2a680f31dda1484034815b04a2099422380d717a201e412680a1036a09fa03bc07b003a01dc307897880ef0434243828d023203dc28e83b907c61084307854112ea258c4b8893312820d1403b8574821b183c26440f7830a161417481190a4a13a401e84fb0bb1036e22f80b79ea6040a048c3290355023629284e880f701ec3078a6080f702a400e807b0c1e117c081894f08be02d4532838f0c9e187432682610142108422380d7011a3d4c5398091027a02dc53a8355035617f41948a70816f0614174811914e201342928345064600f41498a6c81230ee404883d30b0a0ba408c84ff0a4a13a42ec40b5851a077a056c291185a3c7437140a98c1e130a046c1b714dd0076046801d0c1e298405a84c2811b007403dc60f0a0d0076307801d00f606dc552407b803a183c03d845f016e12fa03dc01d00df183c25b4065854e391a00ec06f0c1e007202cc2210915007605a801d01f60bc403280fb05e202b447d845f09360fbc27683b3037e025422185250152016432186410d961bac231834500f62bac5748aef01060bd203dc4fd17f9016630580f6803b04fc05a80fb05e211742f180db08be13b4079854d037e0254211824f0a4a149c2b0807b086e007447d89b10b3e048c29c805900f2038c159863f0c86026431a86390ace033c0fd89e880f706fc28e80fb0c1603dc31f866d0aea27a202cc40f0219007621b845d04de178c06d8eab00f60c14181856300b2001c001808d0532007437185190aa20adc1408e730a4e138a05ace170169042e0c98e90816b04fc07d82f108be076c08284fb0aaa14641598323013202d414b829319723b4400d83ed035a37ac0f488d10216278a086c43706ca0e1a085c24f1efd03de586857b122103ce3058a3e81d312544f4406f8c1e01bc07d857e80df183c28582090b26093c301859d0846035422f806f08c20d1457884ff033a13e40418e910c7e190c33686cb01d20cfc20983e315a203b42a18371050a0be2076c5d9021a137c09d853281d31b4422183551bae0bac2a1832903560e54052856115a2083c2ed406f8886108c074833f00de0b0427c406f88b6036c03785e706063aaa074c44308460f1423186eb0dde190433d857b01c613e403c85570dbe2bc415386e3050a0b9402989ea818b105475c40b783b609bc0df81051c2e02ac293852508f613ec28c809505663b0c10881d702160fb42f040ab820a146414b832281230f141e68a8c80f711742f180db1d560c1402c808d034101be22d855707ba12641ab806f01e617640558ea1075901de2bb846280e3155c758406580a2025202bc42f067501462ca859100270134009404584ca17da014c0650bb5009e01b872d03a100260a58d4e800b00245608051147a279c08a8009163229dc0ad8267048a208401480db000a0c2402284bb006e015c13580fb018a094c48780d50102009c2f485110a26066c63286770cfa06040bf866d0cc619a40218eb3087210fc02f805d0d8210441a6812b02e1009e06a802717ce36040bd8093047610dc5ce832480af099c4f381ed159a015c0be83470cee065c2f48bea808b014451e89e7022a29dc0ad82450052143c0b2866b0c4203ec022405793ce07b4566812900ad0146004805114b9015e0be81c280a30024622825909be04540fe82430052181403d85eb00ed00a6014897b00122c6451e841f14ed01161bd890e805300240148efe808704b40b984bd02a900a60048ebb022a07f43028a99135200a402185330a3a0aa45aa404380120df427284ff016d00a60048ebb1532056c121850f00e100260028009155a273402182b3012a054c73480291d2e0c8c25d85e90c1a0edc55f85c9011d010e0048aad0c1a2afc02180510e21010e00489cd14c62ab412c8a2d02b6257c3068abf008607b4022805114c6273454f8129145a14cc0ae84f5027238040b08d20808b298c4e68a9f0252001412c8a2d02b6257c3068abf008612ec02280518a3a015a022c53302ba13d409c8db8808714b43888119153e2aec0948ab700d233145b4401386463adc14b836e8013001400489e70c1a287c00982b3012a054c70b81db020a026419185611416276450c829705261a342248a1313ea1a141aa8338802700244f3860d138226d4009893b143e1c442428a0a802700244f3893b01ae27044da805113b1002600280090a1e010c0f680130405010e00280090a1e12ec0218a3d022a17a4048826f0566025473481bf1d2e135c292810b008a3de2048ca77147a056c1228115000a25ec06b826518ca05f4566826d160612140744043800a002428784bb0bd2010c13782b3012a39a40df8e9709ae1494085808f828e330c022cdf502963712021c60d001217a42878005008601145d08013128e28c4094808f0a3a29340ea81750cea194c290408f946202444a34045800a011400989a716a60aa428e826d01d20012022c15b022a09641218005097601141098ae117ca3c7a022c15b022a09641218005097601144b6812902fa31945f28be30cae0572022c005097600dc0ad82590486035c632817d008a05742998dd109fe32d42e88ad705be372a022c51d05522b72021c0050a1e28a454b8115038a29a4009cc530e410026002800903d207b410187110a5e) (ReplayFast.packedGroup 6 0x4c018860f02321474042407d80fa076c25581191b6e1474292825503c6183c04580ab016a0aa453284b314e502d651784b3147102ae56384b315fd022e210894f128225dc4b1815b079a050203ec00b0c1e051c22f8af7084228ec045890d1bce18fc398812d12f20acc70b80ab01322b2c00d807c811729d407d897901ae0994096864d0e4a3ca40be8acb0e4203e46298b090a1e0fd2042c265154e01a429086510ce63be451540318c1e2aaa00ac26506a5002e00a808500de022c00a800b05e2117c1be8337088200540058589078a08b401881228117183c00a800b0b12031404284e11d22190c365814f096d00c61a2811e804f009c26f401d8c1e12fa00ac01500161c1a00ac60f0016022c2118015078a04341788095003a021410b80b50c8615343658051006100561e2800b0116021408280130846110408e8253015625d411680b5068a258c4b883e90029047600582f0820b0e2c22f801b0016022c21180850026085c32186cb016a041470b814f12ed04160a78ac8816b029403e4013803a004a044c3550111022e45e82f1010a05640828e1709f604fc0b4821119662342032c1b90129004e307895c8017117c005837d0c1e002c0098085096e022c19b80648117002c1e2812301f6121c09c80a30726193c30e808b023d02463018a7b1af62b42045c441068a0a9c1bc813c80cb0314210808701f6121c09c80b480270824005c17901f6002c0548013010a183c08682650726193409984bf01e6056c12280311d9e1024032826d00a20e9a032c4bf021a035c2a6817d0b9500c625f849708423cb4277401381f6002c086838b08be02141f98b2f014604740a483b30362019430782ec8017183c0bc808501f610ec1c5845f00160cdc210801b00261c842c38149080e102462983210a1e013414281a70a8600c40458aa70d1e2bfa045c08b15523c041aa838481173c9c347872304fa29ca018c95d0d1e25da009c38b08be05e400583370036021407d8441002600c45638aa705862bfa018c17901f6002c0098421006202145648a65153a021c13280b48063035c04282610e4e19340488a73155235ec51c4013810a25744a7894112c60f14210815b04be050419b8976801705e407d843b0716117c00587110e42161c0a480f90812314c1f683210a56013434085d90a76000c01885350249002e042817901f611041c5818b00162f4403c801302c22b1c5538f7d12e9004e0428441030e004c1e181890842022a0c4c07b1efa2992009c44115862a8c1e28f7c801708a4113822b0312319c0058ec50025062e04280fb03162b1c5538aff096625d20c5c38b010a117c1f6818f01f606340c5418f83620d7c2418477091906361c5845f07da0194561809115d1062e4ae897112ee152c1a2855c8313160c753418792ba25c44ba893312820d14013411d8166081410a8da881f31c44390858702921494629800b0e12013200ac4370bc609b438887210292149400a84070016047407c838282eb123c53d825f15a1058657383c31601057e53d8069160d01961e1806482bb109c17a41598c1e13b2066c4510199043e12f810e82ab10a473b412f877204ba0a7c4270b4104e612d8138829b111c15a414989020a5203bc18d00ed051e18481b6828309241fc413b961a0a1c577413984d21602032c34500c904b623e8a74824b09b40f34027822a009a08dc3750235031630784f881230d54051844701ae0e3c062864d0c9e0c3c30e8090818b098406241238c1e070208fc60f0a1500a62988028823b10dc7ba8401063e0d64026411b806a0ddc0d641118592392a042c18d0109036e1508044819f0bbc656408580ee01ec00e860f010902d61c9864f0c72193409982370ac2033a042c0db08be040c04282650726193c31c845f02f2044403c83910c16046c27c8b0d016a2b240fb89e282370f140518421027a0e4c327861d0c72193409980d708820d5411b81ab061e158419484c5019f0e2c22f83911bae07a42a185db0bba13fc1f6408588be021405b8976810b250422f810306aa117c0bc8487021a02d44b1825f0b5a10841e28441010a118c067866f0da60e5c4ba832d065e3be2067c179087609441aa845f090e043405a89630b5a0e2c0598421078a11040998bd100f20da4142832112660bec20481290bfa0d845ed408584a20d54210877906120f1422086e90dd61bb436881330e4a18e418e83970ac215b42b88975054e25c427f80850a86176c0f483a1019d021612683551bae0d9c2f68085093e3b5c28885648117111c2908345031501de03b808b0c1e008e0118af6811705ac03bc07b00ee022c08d860f067e099458080690a421944339845f016a28ec565810f13c9046e3078475011701dc03d801d0c1e022c210811d0236142c2bf8521049e193432080e300f201c474884f8823703dc1ee811a823b183c1d9826500d21484328867308be0df4146854d01e6043c30589e8821f056c344408b821e183c04540c5883a09ea045c08b023613e41e6808b0236142c29087310dd21944339864d0e4a164c0ad84210876094406c8265088e035c22f8463068a180c1268af10b960f8c27f817b018a03b61078f18818b09341388ad1018a03b478e83248237108413284ab01ee04641f1851d023628dc51c8a33145e0d1413d411b8552)))) (q (q (ReplayFast.packedGroup 6 0x181405a860d0122027c0d981f301ba064c0ed81890156027405081b90089037604e82430c0a02d43068091013e06cc05280dd0312181405a80950c1a02442b08243013e06cc12b8327022903761218605016a1834048809f042a06ca04fc28d1c2e04dc0c98189013e0662054c3e1063102460548b3701222bba054c22515de26145928a450152115c06e8a80812317bc048422581fe02a2110c22504420492112c22515e108ae05281f3069108965988225016a0b9c21780b504b6113405181df1ee23dcc5958ab500f208a621883e7043a105a112cb370c1a2bc2110c101016908761ff86f083bb11540ee421b939e07fc4f5421393f628144de89af003224d2092c9050436049410981b303ca0872109c2130437181448d42138486084c10d821d8c1a246210dc8bf024a115c10a8915042f0dcc1f0858507fe1294248421583e60662109c0ff02490376290865300d2035c06e82a9055606ce56182130366085456a8455158618141f083731ef62b6c1ff819f0946124210ac1b30202240c561821512ca096c0ef8ad30862183456c860507ce1b7456d421581fe06ca109c60d15b107e617e86130c29075e0eb817c82e3090c126816282cb1c94333824d0bda31540b2411182121124227818f03b6034a05cc0b902e204440fc8cec8413028c052896883731cc434984a0805700ac18882d51dae1b840dc4205898e197a045c09101162bc2101c2570101080610080db04ce034a100c25d04b2031204fc09f03fe05e20fec98b06fe26220f5c25903d507ee103808082872bac482844d01463dca004c0091912357c0a18d568013002463f814518f900260a8800883f305c41638cf683ef00dc7028f35198d05c605c811105ba0b14677411185c20b7c08840598252097c336863500b205c205cc0b91e6e0b8c1668e4883b301a447c40e983da03a20e3cc91028a324a06fc1c7059e076406f41f584ca077a0f7c207041a07dc56741ed8416081c0f989da83d7096c49641c7859e071c16a82bd19dd071e67382c91c6d05061478597033d044e06d819d031e05d40c080a7035903ae0e380db04ca060204bc113008901f603e88b701fe050203ec8e70c1a23d404b88e702820f841f583e711e223a447788ed014601f47b0409791ce050404b88ef08621b740f6409791ce025c0f588e70c0a23dc25580f711c2239407588e283d7239c478844d01460d540f581ed8c0a23da0f5c141020e2384475800b11d9025e30688f480fb025c03e4167849619fc0b340cf83d6033c06580c9191d07ae6538da9018e35c20f3c1ad03f205d2086c10d0c1a051a0f1cf131e2106ee06d8129035904f630681ba825f04f4302812e824704f4306812283bf1134051839e8003000426641d780020c1a0eac00117ed07460008d7c839f00046a941c780022e6a0e2c00103e9070e000870c8383000456f41bf8002255a0ddc001168906e60008350836f00041a741b580022d620d9c00115ad06b60008acc8357000457041a780022b8a0d0c001133506760008b0a833700045b04197800229520cac001169d064e0008b2c832300044d0418f80022c420c6c00116c9062e0008b66831300044c14187800225b20c0c00112f505fe00089a682fb000457c417980022bb20bac001162d05ae000894682d300045264163800228f20b0c00114b505760008a1882b3000449d414f800227620a3c00113cd050600088f2827b0004487412f800224aa092c001122d048e0008928823f0004509411d8002236a08ac00113e904360008a1e8213000458141058002282a07cc001152103ce0008a8a81b7000453b40d980022652069c001163103360008b46818b000454c40b580022cd2055c001164502a60008b32813f0004559409d800229fa048c60d0c0a2cda045c60115dd021e6b980c11931021612182070941020612085a71d3901f62248355077a0a9c1cb407b800229a456e81e114610016000800480bb000402e407780022972037c09d025e01bc0f782d51c7d01be1708f5080bf000453b897b16061cd458c405d8c0a26a2027c0010c1a2a5a021c6010c1a27aa018c6050c1a2d8a013c3bf02b9008e0008b548023027c008401d918a23f448f81e111e1004e12c8e708017035c06d400188be00041be860f0002002c00e8001001611d414680a90a9a05f412f80130492056406a8de70c4203cc0ad82248027004c000800b08ea0a342a680a908b2178c06c80fb021a111c25981c709de158475582ad074e0ecc17d851d044e03345e8846100f23df2009c00b0025007603b801c802705ac01140018c1e004c283807b00fa002c03b801300de16241248013001601dc0378de70c86198431c86450cd2198c31f866d006205ac2c9815b010216340d985a508be05a426f802704020454230819502c6034c10e810902fe060402f805d009e014c0218001024618cc1f185791bdd01ee009803102d6002c03b859300de117c0b484df004e0454230807b07ba0cdc65d812280f7117c009800b00ee164c03784df022a080407d8487018a021c122854b033601ec33b407d8026141c0058077002601bc03e801302ea0c5c2c98589049205f40ad80d51bce03f431f407d802605d4005807700de0c5c2c980fb090e035c1c780910c9901ee3988521023d00c6005833f0027002c03b807d00f6) (q (ReplayFast.packedGroup 6 0x88c175405d832a066406c4015807a006c00084270096051c0d680db031e04241aa80a5002a0604027ce69012a04fc03280ab013a173c1db40158892035c0228069009e0052026c15d03320562011c1bf033203e2000c01b0402137c000804d0c0a01dc0d380c503e207ec09780fb00460172027c64d0ca217f43398335021d0136027801b01a600040d680db02c605c4026812f01f6017a026c15b01aa013408b404f89be006c0dd80d3000206b406d816302b608040b885f10be605cc33786750c82194c7668e91030203ec09740298106059a000c4df003605c401e8005005206ec0698163035a036c0ce815b1ea604bc0e8821101aa000403c854f009b18fc07b81088003155c03886df031e014c00080a50c7a3752014c4df003605c401e80050c0a069c062819b03e23d4c097842f053e027c34a86970c821c9431c854f00f202b40388053031602940d480d08037001400d80fb007a04dc26f80290c0a01dc02e80c5040e008e0f080228053006c00280fb007a04dc069816301b601340c0401b8052006c0c08005007a04dc06980db02c6013600c81088053001401e8137025e137c100820f02e207ec027401b800a00f409b8183041e0e2400d818f0c0a062a00dc005007a04dc09784df040201340fd804d06aa0d741358005007a083c0c18389026e04bc21780d5040205c4069816301b60424088801b02b6020c28f80850c7e1b1c073815506d2075c2a1828500520c8a026c005007a05c410781370402137c097804f033a155c06d816302b60444069826b01aa042428f80850c7e013410840858c8e19b409380fc809f18140cd8207013e155c13986950c8201362a7807918ba1b8a01ec04d021a00f41be804f0109003e0a48121001e3af2042c37d051a048c12781cf040a02840b180db030204240c7826503be0aa40ce851d00a23af2027c1491cd20acc04a806517be074c1db809c809b043401e804d040a0864086803d06fa040c7348153027e0edc191404d838a079a01ec1cf000a09447a9837d01ca013c0b880fb010a116404b851d1d3608e415682310b1e319c026803d062a0c8a072c25106fa03ec146808582e20214050c60d02fe06640c6408582ea058c06d819d030204240c78547084e035c132814d00d2028c1aa80f503f219340be81331d962f42027c0051ea60df4027817502c606b40be80db033a151c30a87230cda18d42ba80fb0a3a060408980a101ca0ab2027c171000a0944027860d027a06ac0b0842b0a2a056c10c80fb02fe021405086930d2a03bc0bd8164840b048c108804f04b20812108c16302fa14dc06d42058c1a04f42c58160837b06f40678b0c835718340d54055857601520dbc2bb036d078e15d84f281170b6404541db8682022a0dec3d7011506e616a808a83670b7c04541a98792022a0c9c3c701150626162808a830b0afc045417985c6022a0b4c2e10115049616e808a8233139c04541058ba6078a005c45100150106020820481ef097c0de40f38c1a18145a440eb81e603ac302860d153503ce302860d16ad03ae30280eb03c218344d540eb8c1a297a046c1e11695012e07583e108b211a407581a907c211642c283ff09220eb4025806701d6161427f81a303ca023410840f185a2022a075c005011b03c404681e9041e076c08c851d02e2025e07581ad028e060406d810902c6028404b40eb81d601ee13986930e6219b403d816b02b2061c2ba81be80f701ec07b8c3301e503de29081050aea05a2046cdb7044e08bc08c81850b0a03dc2ed82e9011903de26784a90a4a00f2078c3e101ed033e1e7808a817703c405d80ce822b181459e40bf817e244a078c0cf046a02f40608c94810f134404380bd018e32aa074ccfb193e02f46584087810e364a037c06f05f2022a05fc083161d02ee05d80c3017e326a06fc2a701150336300860d122605b458740438086288c30289e8817307bc074409f8c0a01dc10380cd0a2a027a029c053011502ae17b80b90115027617980df01150246143808b813a05e40788aeb06fe02740bc808b15e203c4575809103b625c40f281b315d202ac09283a508a22b9a048c09d15d202ac092824f02f2024408a81b3070206e208ac09d01e22bac045828d15e103c604e81790372027457380f10156049453685210c9a19042d58a3281e3027457280ab024a093c0bc808b15e2115c08a864d0c9e19043418e9115d203c4123809081e3027405581250c82093c7488ae901162bc40bc80f10287014423640f1813a29b40d98ed90ad2029407889dc822b0274573817901fe29b429089708117027408a897103262bac0c481b304c6022c0a18090832702740bc8193037303fc4b84193813a05e40c9843101160dcc048408b8b4a17bc0454193813a2ba42298189036602ac1d28124831317bc045809d022a25c4134845302f202ac092814315d616341f081dd06fe02641cf8ae882870e2c0558125085e02740bc81431ee2077c03c8aa304522ba208ac09d01fe05e206ec3b10bbd02ae04e810102f10276302809d0156037408a83af04410456055809d0696037605580dd013a079453381b3020204941218115013a07cc0408b29033203fc4c0411588ae085a06ec605013a2a0c595825902020494040820713f102d6105808081571834048409f8b16087c01f409d8486) (ReplayFast.packedGroup 6 0x1c8405983611176029409480591b45009e013800b048200dc0cc8085007a00541e0822b0102006c044825906b6253404d894a807b002c1208037033200040428431048e0f9c05b840706b609cc02b86950c82153c3028079082e2582013c00b048200dc0cc808503d6020400a80b7004d00de00581ff03e6081c0008085006e3a7401e80a3089a07ac070838b1ee6181403c803f13aa079402e403f800210c412383e7016e101c20b821a807b02140008015125e0f9c05f854e806f081c0f9863f0e623d8449881e5004f181449f401183ca237a007ce9d137e27f413b89b280170044051800b00be009a005c05f006e003c0088001007a041c005807d147207d4512400b8016242c539853715e9002e0518355008a23e4483800b121100f601f8a40806f003c0088085000200dc02f804d148228e4512803d146d013601f8457009a29cc4f18aff1b0601a415486510a3a19cc090810f1591013602288f9007a2422022c0a3089a092c08581170ac218fc0398731076900fe0518139161e244c13a8718807b01a46c1864f0c3a194433982650772028c226838b06aa08dc1cb856101be067c23683eb0a3a3be4053403780be00440518027806e00440518269001e077c51c8a73008a2bfa007c0270c02000408080270b4a0004008844d007a0f9401f8457001e0e4c6c18ecd04aa02c45328f2b00e63a6c029852d00a214bc0268a6e801f00041f2802707960044051838b010a193432786410c72013c46889ad137616ac4ef814113c20aa403480df0a3a352c00780b2809f083406b403f8796028c09c89eb0e3208340298e74807b009c1e58001086200442348457122629044f5815f1a16321c030805305a62bf2013c00108620044051844d00be009c01e80b707ce04e4489821d1ee6013c062403d80221134051805f004e000421889e914f22c6c6c184570c9a193c234802d0c8218e41dc80531e7603440f4857d03de014418540279de619443398269000210c401383e7043a00dc29e8f7300f2105c5158a61008a2a9a01bc07d11f20114484402794f228fc0ad839d16090046042894f004e25fc133844b1282056c499800101b200541e08355007e25d428f805f117a035412584290106045c31f86430c8e19b430b86cb0bea05cc0bb82fb00b60cac180833306d2132c2b5812b007a00dc00880d2807f02144a0894f02b6009c4bf844b01b200541e0835512e6017c2128941117a3d0406a8083007e18fc32186170d960c341b440d9810a009c4bf8941129e056c00080d912fa0f9c4ba82470a3e102408088bd01b601ac4b940db80fe3b3c29681a90049036604280270c0225fa013c085129e24cc00084570202009c05b802d12fa064c0298119041a036406885ad08da048429680510a5e01344b940d98c6e18ec32086631e82055c4b981290286258a013c001010a250408088bd126600541e08083022e190c31c86cb01b20794013897c81b316b42b7896281af014c06840d386aa3a447788396818b031429e8912818b000447f8a2b1562092c0f280b7153a2aa41418ecc817f021405f820f126102fe0428079010600542ab8c22816f0d2c000407f80fe0002053ca3b147e28e45178941135a029c51240a180fa1454483409f8a2a26b204ec1b903663902014c42d147e29e458680610051025e103801a8053056c0144095840e07cc467409180fa250451c838d145d01360268cfe8117031c0458179036636442378d9480630004219843108ce0a340698031012e027c05040318002034c04e84330862119c05b8095006202443008e39018a2bec0ed8b0481230a3457e80bf161e244c2a780910c86386c365836d0a8616e458d858d0bb9034e0188095016e00041468467086602740698e271c3606e466c40d38c0a081c4e288df137209dc50240c58002119c04b4031818a0004067828d08ce10c404b8030818b00042188467012e06f204ac00108ce0a3405b820f012a10c403784d3020a14042538043018a033c01881bc818b014c67e40b780020a34233843308620ff41ff846f053612e4275850d096a02ac1078043015a3a2c31540ad811e17a40364097841e163404b409f8122027a050c0f315fa180457d409f961e180409d409587fa0ffc04a409d886a000204bc3fd07fe037204acef50759021607f800080f702ac04e83e71e9501de1bf821d08aa07246ff40718a7217242ac4065843a0a2a02fc1010001017650b88df03be2872027c079082d0136679831318e901160ad80450e3a0e7201ec0351d1d009e0418026804728344db89c30032288a00dc0cf00a605b200ac977002a18144cf4015928625dc00a860d133900560d089530202230c0f28279009625ac4cc80b3014a07cc13b81cd13121a4c1cd8937132206c402c80df1b650016127824d00f9000601e80010096006c0b881d1000a00540b18197038602040cc807d01f605aa002c03d0002006c00280231cd20254032804f0156027408f85cf0235008e00d81d1007a00040258171004602dc0024023833a06840cc81b4802b00f40b8801b0002074402580150046053c0e0804f0332061a011c0150036074401e8001009605c4011815d0456013407d811c8047005401e81710036000421381d10096013c01181d503860744139807b0d261cc431a81a500ba011424583350322))) (q (ReplayFast.packedGroup 6 0x21400640118006002c3068b0880130004001800b010a00245898a1b13462d6c103825b0102008a004c0090006002c04280590022293c584801504b6017c491858b167e14c403f401180b2000c00580850002040400689791476003e4868275025900361fd8081003900260008101015601bc001800b010a00d42b980091bd600fc46c893913ca284412d80b48013000c0058009007e0f445084009800602ac2b9806f006a06bc659821900020404055806f0006002c042800908ae11b437c8469001a13745db400d85461274056400980120f44584860916b900265898b5b124e005c0404007951a020447e4005949e020403e40038002115400986f900021154001802d0006001c287801300020404042800500960dcc27f806f015614cc157803508e63c8c29484791dee00cc00681e9001e077403880090bd2023a004c2130012027a007cf0b07560102006c1a3075602ea004c24303d609cc34a8641001e013403e88b51196006446f4005800e0004080808500120044002824303d609cc34a8641001e01f428a88d28013001c0008101010a0024002800d0c1a152428a807d0102294a006c001020202140038009000a156c3068b4101022472002c0a1000a003428a8afb15ea25cc300838115fa0a34562400d800a28e451f83d10c0202441468a40801301441068a3f0a2a2bea001c0070a1e004c0428043000614bc237800d00120094017801f00960a3411c8501043202e42498d2b1c36389c0158cd8803f084c0298cf1190e0cc408a8af2801b000400980450086040404280931e0600c475084ad00c90026237808b0012021c6718627030a33aa004c18901e2338464b8627017a32a2001c0070a1e14cc021801300de0a7400180670155001e009800108aa11a400980010806101421880210a5a14c403780ab00ee072c24e82b108e6001c00f80330072002401b80c7001a00a40a8814b1af100a62df805d0051003601e800d1afd00de009853100de12c428d8503015611cc296803719e6332c68084c7066205bc0db86c50a4500de00080130a6202ac23982b100de12c40e584890a5a0404042803b03ee32cc2df81c7017a011c0a28ccf006e3292023c001002602ac08080851982328c01bc331015e0eac01b8041841e02a201dc0130a6201bc258852d0b7e00fc0f187010c5a010401d8099010e03a419881b680830a94257833c8077004c05584730562021401f81e301da1bf405786f5194a010465840098002004c055847302020214004804718f2322401d80bd019216fc63d8c8100c600fa023c0c71a8200f469f8d091a8a3cf469e4039802602ac23980250072359c6858c871ad2357479e8d54807337ac02380390052188c37a80411a4e38247018bb11b79011e6788c7302623322014c03900a9008600084310026040404280491caa35ac67c8d37004200e4027802900b613fc0558e5b08e61694023805500bb04d40f1405b8026014402e8e2a809f05a404e846f1cb500a6002805b0836013c0308e910c921cbc2f6854700522bea030c90903b222f2024c0010862004c08080850092016c06783d1009e2bec014891080b7242c57a8a390a0a29ca027c04b09fe01bc05581cb08e601b449989e113d626b400c89ba8093000421880130202021402d8049018603240658caf193a12b4049803109fe03b2024c08500b6012c1ad8013000204041218431083609cc34986950e621904030804900e6033c00a804f19ea03c40928ce908de33fa039c4ff00de072c036804d001e232c29088b480c338a466e80c7018206cc6c68dad09fe01d4037405b800210c4080808500a2017466e80c7018236346d6805b0959017602880850432016e14680ea806f02145828051006d0166106801080a3081c008404f8d2a19043498731018e03040718ef31249011600982890001010e1bf8000807b36546c28d431a1e04c46cc401380020f8402783d907be02140808043043201440298059008a090c01b8013007a1144139869319021cc403484d480b3183400083e1009e0f641ef83b9010a001404880590036242447c88bd0776240202cc00107c208641ec83df0772021400a8a7315922bfc02c8069025213646ad4051810a00fc02889ad1266278c4e8844511a10146306803e808700041f083d907be0ee4146804300a2016600280530199014604280eb008b28fc58680451221013e04280110172081c106828d147e25f453c8b0500322c6a026ca071d3a2352022c24b003500fe4f4803f010a24f201fc25b0022002c0008a1b06fe040450a808111b900f6042896f118e080c00a4037932e24845a6825b0101009e54981e116a1008e08089268023002c05c801113ca0a344f589ad13760214499801913c1004605c800b010a082c49e8a1b051a008a005c0850002002c0088027006e082c0f6893d004626dc4e18a0d04da115c73082a8806f0214013800b048600440cc860d1279009e02f800b048600440008085040e0664013803d002a00dc30689591292231c13b898e807b081c01e80810c1a152201ec60d118d00de22b838b005a014c23281430166086465382090432037c66a40278016081c008808501d500460058037040e009c00086050202004404a4037804e0004005838b010a090c0cc810100fa230445a88b90c0a0734464869308ae) (q (ReplayFast.packedGroup 4 0x3600480850006002c0038051004e268a003c00b00060024002800d00a202dc003400d8012000c0058085128a090c25086930e62289c2908a4a80130004080800b000628ec53a815b010a25e40008005121a01ac57b8b0100322c5422b802d0016000c4f2805314ea000451d808512f22c0400c806905522c54642832d020e050464140058002040400240078c0a2962002c00d0016000c00288d9040e004a002c007000a002400083eb001a0214001800b07f6090c0088a4f14222a3410381e1001d004604080970022079423f40078012000400283eb001a090c001800b010a231400f8014800b0034042800300160fec00289a3118a02d400a4005801a0214001800b07f60144003800503c2247c007c00d010a000c00583fb048609cc34a86411d3a2d2a006c0850016000c4bc8a3b001e2c22004c00b0012000c02f8a3b1612243408b863f0e62002c0018085025a25e2004c0850016000c02f800900020034009820708fd004e00980850006002c527801514222a34103808c801b0fec0f2810700220014006801d0b162cfa008c20703e6275a004c003001600040048011162600fc52b8b5b040e014c11f80cf02da008a008c0010202004400480590006002c00b8a3b121a092c00d89e4803f025c49c401780220164009c0030016) (ReplayFast.packedGroup 2 0x2430680850016000c004805f00022364103801c8003000400380850016000c004800506ba003405b800f002600440fe401384ee102a008cb43150e006459c400f800200141f3843108d2102405b8009010a000c00583fb00ae0cdc03f83210a3214c414c807b0c0a0d7c55e85570bb1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22574 : (runProg 6 (evenMask 217) (s22574,get4 s22574 0) p22574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h62 h64 h72 h80 h88 h103 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22574 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u12 Z1427 12),(R Z5385 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2315 109),Z6436,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7583,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4647 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5548 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6737 u68 68) u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5127 u96 96),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u45 Z1885 45),(R (R Z5726 u96 96) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2678 u84 84),(R Z6870 u68 68),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3795⟩,⟨⟨(R u29 Z1261 29),Z5270,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2184,(R Z6012 u68 68),Z2184,Z2184⟩,⟨Z3029,Z7210,Z3029,Z3029⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4533 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1477 29),(R Z5411 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6548,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3337,Z7699,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z518 12),Z4691,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1762,Z5595,Z1762,Z1762⟩,⟨(R u49 Z2529 49),(R Z6761 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3633⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5169 u103 103),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5760,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2808 u56 56),(R Z6960 u70 70),(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3868⟩,⟨⟨Z1348,Z5298,Z1348,Z1348⟩,⟨Z2223,(R Z6082 u70 70),Z2223,Z2223⟩,⟨Z3050,Z7321,Z3050,Z3050⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4560 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1503 29),(R (R Z5463 u86 86) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R Z6606 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,Z7749,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z574 12),(R Z5065 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1821,Z5646,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R Z6802 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3690⟩,⟨⟨Z991,(R (R Z5211 u86 86) u96 96),Z991,Z991⟩,⟨Z2031,Z5799,Z2031,Z2031⟩,⟨Z2942,(R (R Z7045 u71 71) u104 104),Z2942,Z2942⟩,Z4143⟩,⟨⟨Z1381,(R (R Z5335 u84 84) u87 87),Z1381,Z1381⟩,⟨(R u12 Z2246 12),Z6184,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 Z3070 64),Z7496,(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4351 u86 86)⟩⟩,⟨⟨⟨Z267,Z4602,Z267,Z267⟩,⟨(R u29 Z1565 29),(R (R Z5510 u87 87) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 Z2452 64),Z6678,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3506,Z7825,Z3506,Z3506⟩⟩,⟨⟨Z671,(R (R Z5088 u86 86) u87 87),Z671,Z671⟩,⟨Z1837,Z5699,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6839 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3738⟩,⟨⟨Z1114,Z5246,Z1114,Z1114⟩,⟨Z2150,Z5846,Z2150,Z2150⟩,⟨Z2999,(R Z7102 u71 71),Z2999,Z2999⟩,Z4170⟩,⟨⟨Z1409,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1409,Z1409⟩,⟨Z2274,Z6276,Z2274,Z2274⟩,⟨(R Z3104 u128 128),(R Z7540 u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4519 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1431,(R (R Z5391 u84 84) u103 103),Z1431,Z1431⟩,⟨(R u109 Z2319 109),Z6500,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3271 64),Z7612,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z478,Z4655,Z478,Z478⟩,⟨Z1730,(R Z5554 u87 87),Z1730,Z1730⟩,⟨(R u113 Z2515 113),(R (R Z6742 u68 68) u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5140 u96 96) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1924,(R Z5732 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z6884 u70 70) u71 71),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3821⟩,⟨⟨(R u93 Z1293 93),Z5278,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2188,(R (R Z6032 u70 70) u71 71),Z2188,Z2188⟩,⟨Z3033,Z7241,Z3033,Z3033⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4542 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1485 93),(R (R Z5426 u86 86) u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),Z6560,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,(R Z7707 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z551,Z4700,Z551,Z551⟩,⟨Z1787,(R Z5601 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2550 113),(R Z6769 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩,⟨⟨Z941,Z5184,Z941,Z941⟩,⟨Z1978,Z5768,Z1978,Z1978⟩,⟨(R (R Z2839 u87 87) u103 103),(R Z6966 u70 70),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,Z3876⟩,⟨⟨Z1355,Z5306,Z1355,Z1355⟩,⟨Z2233,(R Z6102 u71 71),Z2233,Z2233⟩,⟨Z3054,Z7346,Z3054,Z3054⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5476 u86 86),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2393 45),(R Z6614 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3458,(R Z7770 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z581 12),Z5072,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1825,(R Z5656 u96 96),Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R Z6811 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩,⟨⟨Z998,(R Z5219 u86 86),Z998,Z998⟩,⟨(R Z2051 u56 56),Z5815,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u62 Z2959 62),(R Z7057 u71 71),(R u62 Z2959 62),(R u62 Z2959 62)⟩,Z4150⟩,⟨⟨Z1385,(R Z5343 u84 84),Z1385,Z1385⟩,⟨(R u12 Z2251 12),(R Z6202 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3082,(R Z7514 u104 104),Z3082,Z3082⟩,(R (R Z4379 u87 87) u96 96)⟩⟩,⟨⟨⟨Z320,Z4618,Z320,Z320⟩,⟨(R u29 Z1569 29),(R Z5527 u87 87),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6684,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3531,Z7844,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z709 80),(R Z5092 u86 86),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1847,(R Z5710 u96 96),Z1847,Z1847⟩,⟨(R Z2649 u56 56),(R Z6843 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3758⟩,⟨⟨Z1160,(R Z5250 u103 103),Z1160,Z1160⟩,⟨Z2158,Z5867,Z2158,Z2158⟩,⟨Z3009,(R Z7152 u71 71),Z3009,Z3009⟩,Z4179⟩,⟨⟨Z1413,(R (R Z5370 u84 84) u96 96),Z1413,Z1413⟩,⟨Z2282,(R Z6372 u104 104),Z2282,Z2282⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7544 u104 104),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4523 u96 96) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5397 u84 84),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2323 109),Z6516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7619,Z3318,Z3318⟩⟩,⟨⟨(R Z507 u76 76),Z4670,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1749,(R Z5572 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R Z6750 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5145 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,(R Z5738 u96 96),Z1937,Z1937⟩,⟨(R u62 Z2743 62),(R Z6918 u70 70),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3850⟩,⟨⟨Z1318,(R Z5285 u103 103),Z1318,Z1318⟩,⟨Z2203,(R Z6062 u70 70),Z2203,Z2203⟩,⟨Z3038,(R Z7249 u104 104),Z3038,Z3038⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4551 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1490 93),(R Z5449 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,Z7725,Z3384,Z3384⟩⟩,⟨⟨(R Z560 u76 76),Z4726,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1800,(R Z5607 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z6775 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩,⟨⟨Z959,(R Z5196 u84 84),Z959,Z959⟩,⟨Z1987,Z5778,Z1987,Z1987⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6995 u70 70),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,Z3880⟩,⟨⟨Z1359,(R (R (R Z5319 u84 84) u86 86) u103 103),Z1359,Z1359⟩,⟨Z2238,(R (R Z6138 u71 71) u104 104),Z2238,Z2238⟩,⟨Z3060,Z7350,Z3060,Z3060⟩,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4579,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1532 93),(R Z5489 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),Z6632,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5077 u84 84) u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1829,(R Z5662 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R Z6815 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩,⟨⟨Z1005,(R Z5226 u87 87),Z1005,Z1005⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5825 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2982,(R Z7084 u71 71),Z2982,Z2982⟩,Z4155⟩,⟨⟨Z1395,(R (R Z5352 u84 84) u96 96),Z1395,Z1395⟩,⟨(R u12 Z2258 12),Z6214,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3092,Z7519,Z3092,Z3092⟩,(R (R Z4391 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4624 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5534 u87 87) u96 96) u103 103),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u49 Z2494 49),(R (R Z6720 u68 68) u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3539⟩,⟨⟨(R Z747 u16 16),(R Z5096 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5716 u96 96),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2653 u56 56),(R (R Z6856 u68 68) u104 104),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3762⟩,⟨⟨(R Z1169 u24 24),(R Z5258 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2162,(R Z5980 u68 68),Z2162,Z2162⟩,⟨Z3019,Z7177,Z3019,Z3019⟩,(R Z4198 u87 87)⟩,⟨⟨Z1418,(R Z5375 u84 84),Z1418,Z1418⟩,⟨(R Z2292 u76 76),Z6408,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u64 Z3216 64),Z7552,(R u64 Z3216 64),(R u64 Z3216 64)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4528 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R Z5403 u84 84),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2328 109),Z6536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z7688,Z3325,Z3325⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1756,(R Z5580 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z6756 u68 68) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3617⟩,⟨⟨Z906,Z5154,Z906,Z906⟩,⟨Z1948,(R Z5746 u96 96),Z1948,Z1948⟩,⟨(R u120 Z2772 120),(R Z6949 u70 70),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3856⟩,⟨⟨Z1330,Z5292,Z1330,Z1330⟩,⟨Z2212,(R (R Z6072 u70 70) u104 104),Z2212,Z2212⟩,⟨Z3046,Z7279,Z3046,Z3046⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4555,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1498 93),(R (R Z5457 u86 86) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6588,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3434,(R Z7741 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z567 12),(R Z5059 u87 87),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1817 u103 103),Z5633,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6798 u68 68) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5202 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1998,(R Z5790 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2921 113),(R Z7018 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4123⟩,⟨⟨Z1369,(R (R Z5326 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2242,(R Z6154 u71 71),Z2242,Z2242⟩,⟨(R u64 Z3065 64),Z7490,(R u64 Z3065 64),(R u64 Z3065 64)⟩,(R (R Z4328 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4589 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1555 29),(R Z5498 u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6660,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,(R Z7810 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5082 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1833,Z5669,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6832 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3724⟩,⟨⟨(R Z1015 u24 24),(R Z5232 u87 87),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z2115 109),Z5838,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u126 126),(R Z7090 u71 71),(R Z2993 u126 126),(R Z2993 u126 126)⟩,Z4162⟩,⟨⟨Z1404,(R Z5358 u84 84),Z1404,Z1404⟩,⟨Z2269,Z6228,Z2269,Z2269⟩,⟨(R Z3099 u128 128),(R Z7531 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4403 u87 87)⟩⟩,⟨⟨⟨Z459,(R Z4631 u103 103),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5539 u87 87) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6731 u68 68) u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩,⟨⟨(R Z776 u71 71),(R (R Z5104 u87 87) u96 96),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5720 u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2662,(R Z6864 u68 68),Z2662,Z2662⟩,Z3769⟩,⟨⟨(R Z1173 u24 24),(R Z5262 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2178,(R (R Z6000 u68 68) u104 104),Z2178,Z2178⟩,⟨Z3023,Z7202,Z3023,Z3023⟩,(R Z4209 u96 96)⟩,⟨⟨Z1422,(R Z5381 u84 84),Z1422,Z1422⟩,⟨(R u45 Z2308 45),(R Z6420 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3259 u128 128),Z7558,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4483 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4515 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1428,(R Z5387 u84 84),Z1428,Z1428⟩,⟨(R u109 Z2316 109),Z6440,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7605 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4648 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5550 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6739 u68 68) u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z5128,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u109 Z1905 109),(R (R Z5727 u96 96) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R Z6871 u68 68),Z2681,Z2681⟩,Z3797⟩,⟨⟨(R u93 Z1281 93),Z5272,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,(R Z6016 u68 68),Z2185,Z2185⟩,⟨Z3030,Z7216,Z3030,Z3030⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4534 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1478 29),(R Z5416 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2333 45),Z6550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z519 12),Z4692,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1763,(R Z5598 u96 96),Z1763,Z1763⟩,⟨(R u49 Z2530 49),(R Z6765 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635⟩,⟨⟨(R Z933 u84 84),Z5172,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5763 u103 103),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R Z2810 u56 56),(R Z6961 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3873⟩,⟨⟨Z1349,Z5300,Z1349,Z1349⟩,⟨Z2224,(R Z6084 u70 70),Z2224,Z2224⟩,⟨Z3051,(R Z7324 u104 104),Z3051,Z3051⟩,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4562,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5468 u86 86),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2384 45),(R Z6608 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3454,Z7750,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z575 12),Z5066,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1822,(R Z5653 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R Z6803 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩,⟨⟨Z992,(R Z5215 u86 86),Z992,Z992⟩,⟨Z2032,Z5806,Z2032,Z2032⟩,⟨Z2946,(R Z7047 u71 71),Z2946,Z2946⟩,(R Z4146 u96 96)⟩,⟨⟨Z1382,(R (R Z5337 u84 84) u87 87),Z1382,Z1382⟩,⟨Z2247,Z6192,Z2247,Z2247⟩,⟨Z3072,Z7497,Z3072,Z3072⟩,(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4604,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1566 29),(R Z5516 u87 87),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2457 u16 16),Z6680,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3512,Z7827,Z3512,Z3512⟩⟩,⟨⟨(R Z694 u16 16),(R Z5089 u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1838,Z5701,Z1838,Z1838⟩,⟨Z2626,(R (R Z6840 u68 68) u104 104),Z2626,Z2626⟩,Z3739⟩,⟨⟨(R Z1116 u24 24),(R Z5247 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2151,Z5851,Z2151,Z2151⟩,⟨Z3002,(R Z7122 u71 71),Z3002,Z3002⟩,Z4171⟩,⟨⟨Z1410,(R (R Z5366 u84 84) u96 96),Z1410,Z1410⟩,⟨Z2276,Z6349,Z2276,Z2276⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7541 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4520 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u12 Z1432 12),(R (R Z5392 u84 84) u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2320 109),(R Z6504 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7613,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z504,Z4656,Z504,Z504⟩,⟨Z1734,(R (R Z5561 u87 87) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2516 113),(R (R Z6743 u68 68) u71 71),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3593⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5141 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1925,(R Z5733 u96 96),Z1925,Z1925⟩,⟨(R u113 Z2720 113),(R (R Z6894 u70 70) u71 71),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩,⟨⟨Z1304,Z5279,Z1304,Z1304⟩,⟨Z2189,(R Z6034 u70 70),Z2189,Z2189⟩,⟨Z3034,Z7242,Z3034,Z3034⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4543 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1486 93),(R (R Z5432 u86 86) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6564,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3359,Z7713,Z3359,Z3359⟩⟩,⟨⟨Z556,Z4706,Z556,Z556⟩,⟨Z1788,(R Z5602 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2551 113),(R (R Z6771 u68 68) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩,⟨⟨Z942,Z5186,Z942,Z942⟩,⟨Z1981,Z5773,Z1981,Z1981⟩,⟨(R u120 Z2867 120),(R Z6985 u70 70),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3877⟩,⟨⟨Z1356,Z5311,Z1356,Z1356⟩,⟨Z2235,(R Z6132 u71 71),Z2235,Z2235⟩,⟨Z3055,Z7347,Z3055,Z3055⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4567,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1508 29),(R (R Z5482 u86 86) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),(R Z6616 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3460,Z7776,Z3460,Z3460⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5074 u84 84) u87 87),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1826,(R Z5657 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R Z6812 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩,⟨⟨Z999,(R Z5222 u87 87),Z999,Z999⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5817 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u62 Z2965 62),(R Z7059 u71 71),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4151⟩,⟨⟨Z1388,(R Z5345 u84 84),Z1388,Z1388⟩,⟨(R u12 Z2252 12),(R Z6204 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3086,Z7515,Z3086,Z3086⟩,(R (R Z4380 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4619,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1591 93),(R Z5529 u87 87),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3533,Z7846,Z3533,Z3533⟩⟩,⟨⟨(R Z722 u70 70),(R Z5093 u86 86),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1852,(R Z5711 u96 96),Z1852,Z1852⟩,⟨(R Z2650 u56 56),(R (R Z6848 u68 68) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3759⟩,⟨⟨Z1161,Z5251,Z1161,Z1161⟩,⟨Z2159,(R (R Z5956 u68 68) u70 70),Z2159,Z2159⟩,⟨Z3011,(R Z7153 u71 71),Z3011,Z3011⟩,Z4186⟩,⟨⟨Z1414,(R (R Z5372 u84 84) u96 96),Z1414,Z1414⟩,⟨Z2285,Z6381,Z2285,Z2285⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7546,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4524 u96 96) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5398 u84 84),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2324 109),Z6520,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,Z7620,Z3319,Z3319⟩⟩,⟨⟨(R Z508 u76 76),Z4671,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1750,(R Z5574 u87 87),Z1750,Z1750⟩,⟨Z2522,(R Z6751 u68 68),Z2522,Z2522⟩,Z3614⟩,⟨⟨Z883,(R Z5147 u96 96),Z883,Z883⟩,⟨Z1940,(R Z5740 u96 96),Z1940,Z1940⟩,⟨(R u62 Z2752 62),(R Z6921 u70 70),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3852⟩,⟨⟨Z1321,(R Z5286 u103 103),Z1321,Z1321⟩,⟨Z2209,(R Z6064 u70 70),Z2209,Z2209⟩,⟨Z3042,(R Z7265 u104 104),Z3042,Z3042⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4552 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1491 93),(R (R Z5454 u86 86) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6582,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z7733 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z561 u76 76),Z4728,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1812 u103 103),Z5612,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6793 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩,⟨⟨Z960,(R (R Z5197 u84 84) u96 96),Z960,Z960⟩,⟨Z1990,Z5780,Z1990,Z1990⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7003 u70 70),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,Z3881⟩,⟨⟨Z1360,(R (R Z5320 u84 84) u86 86),Z1360,Z1360⟩,⟨Z2239,(R (R Z6140 u71 71) u104 104),Z2239,Z2239⟩,⟨Z3061,(R Z7362 u104 104),Z3061,Z3061⟩,(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4580,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5491 u86 86),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2398 45),Z6634,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3465,(R Z7797 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5079 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1830,Z5665,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z6829 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3718⟩,⟨⟨Z1009,(R Z5228 u87 87),Z1009,Z1009⟩,⟨Z2083,(R Z5829 u103 103),Z2083,Z2083⟩,⟨Z2986,(R (R Z7087 u71 71) u104 104),Z2986,Z2986⟩,(R Z4158 u103 103)⟩,⟨⟨Z1396,(R Z5354 u84 84),Z1396,Z1396⟩,⟨(R u12 Z2260 12),Z6216,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3093,Z7522,Z3093,Z3093⟩,(R Z4395 u87 87)⟩⟩,⟨⟨⟨Z429,(R Z4625 u103 103),Z429,Z429⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5535 u87 87) u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2496 49),(R (R Z6724 u68 68) u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3540⟩,⟨⟨(R Z748 u16 16),(R Z5097 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5717 u96 96) u103 103),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2654 u56 56),(R (R Z6857 u68 68) u104 104),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3763⟩,⟨⟨(R Z1170 u24 24),(R Z5259 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2171,(R Z5988 u68 68),Z2171,Z2171⟩,⟨Z3020,(R Z7180 u104 104),Z3020,Z3020⟩,(R Z4199 u87 87)⟩,⟨⟨(R u12 Z1419 12),(R Z5376 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2293 u76 76),Z6412,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u64 Z3217 64),Z7553,(R u64 Z3217 64),(R u64 Z3217 64)⟩,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4530 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R Z5405 u84 84),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨Z2329,(R Z6538 u104 104),Z2329,Z2329⟩,⟨Z3327,Z7690,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z513 12),Z4682,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1759,(R Z5585 u87 87),Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R Z6757 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨Z907,Z5156,Z907,Z907⟩,⟨Z1956,(R Z5751 u96 96),Z1956,Z1956⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z6951 u70 70) u104 104),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3857⟩,⟨⟨Z1333,Z5293,Z1333,Z1333⟩,⟨Z2213,(R Z6074 u70 70),Z2213,Z2213⟩,⟨Z3047,Z7285,Z3047,Z3047⟩,(R (R Z4256 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4556,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1499 93),(R (R Z5458 u86 86) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6592,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3436,(R Z7742 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u12 Z568 12),Z5061,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨Z2575,(R Z6799 u68 68),Z2575,Z2575⟩,Z3682⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5203 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1999,(R Z5791 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2928 113),(R Z7029 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4134 u87 87)⟩,⟨⟨Z1374,(R (R (R Z5329 u84 84) u87 87) u96 96),Z1374,Z1374⟩,⟨Z2243,(R Z6156 u71 71),Z2243,Z2243⟩,⟨Z3066,(R Z7493 u104 104),Z3066,Z3066⟩,(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4592 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1556 29),(R Z5500 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6668,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z7818,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5083 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1834,Z5671,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6833 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨(R u29 Z1044 29),(R Z5234 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z5840,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u126 126),(R Z7096 u71 71),(R Z2994 u126 126),(R Z2994 u126 126)⟩,Z4163⟩,⟨⟨Z1406,(R Z5360 u84 84),Z1406,Z1406⟩,⟨Z2270,Z6241,Z2270,Z2270⟩,⟨(R Z3100 u128 128),Z7533,(R Z3100 u128 128),(R Z3100 u128 128)⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u12 Z460 12),(R Z4632 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5541 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6732 u68 68) u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3566⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5107 u87 87) u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1871,(R Z5722 u96 96),Z1871,Z1871⟩,⟨(R u120 Z2665 120),(R Z6865 u68 68),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3773⟩,⟨⟨Z1254,(R Z5263 u96 96),Z1254,Z1254⟩,⟨Z2180,(R Z6004 u68 68),Z2180,Z2180⟩,⟨Z3024,Z7204,Z3024,Z3024⟩,(R Z4210 u96 96)⟩,⟨⟨(R u12 Z1423 12),(R (R Z5382 u84 84) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6428,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3260 u128 128),Z7559,(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4516 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u12 Z1429 12),(R Z5389 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2317 109),Z6496,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7606 u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z474 12),Z4650,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1712,(R (R Z5551 u87 87) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5138 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),(R (R Z5729 u96 96) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6874 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3799⟩,⟨⟨(R u93 Z1287 93),Z5274,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,(R Z6020 u68 68),Z2186,Z2186⟩,⟨Z3031,Z7221,Z3031,Z3031⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4535 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5420 u86 86) u87 87) u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7702,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z522 12),Z4698,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1765,(R Z5599 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R Z6766 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R Z934 u86 86),Z5177,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5765 u103 103),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u120 Z2815 120),(R Z6962 u70 70),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3874⟩,⟨⟨Z1353,Z5302,Z1353,Z1353⟩,⟨Z2225,(R Z6088 u70 70),Z2225,Z2225⟩,⟨Z3052,Z7326,Z3052,Z3052⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1505 29),(R Z5470 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z6610 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,Z7761,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z579 12),Z5067,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1823,(R Z5654 u96 96),Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R Z6807 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3694⟩,⟨⟨Z993,(R Z5216 u86 86),Z993,Z993⟩,⟨Z2035,Z5808,Z2035,Z2035⟩,⟨(R u62 Z2947 62),(R Z7049 u71 71),(R u62 Z2947 62),(R u62 Z2947 62)⟩,(R Z4147 u96 96)⟩,⟨⟨Z1383,(R (R Z5339 u84 84) u87 87),Z1383,Z1383⟩,⟨(R u12 Z2249 12),Z6194,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3080,Z7498,Z3080,Z3080⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4611,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1567 29),(R (R Z5521 u87 87) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2468 80),Z6681,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3527,Z7828,Z3527,Z3527⟩⟩,⟨⟨(R Z695 u16 16),(R Z5090 u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1840,(R Z5708 u96 96),Z1840,Z1840⟩,⟨Z2628,(R Z6841 u68 68),Z2628,Z2628⟩,Z3741⟩,⟨⟨(R Z1117 u24 24),Z5248,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2156,Z5854,Z2156,Z2156⟩,⟨Z3005,(R Z7138 u71 71),Z3005,Z3005⟩,Z4172⟩,⟨⟨Z1411,(R (R Z5367 u84 84) u96 96),Z1411,Z1411⟩,⟨Z2279,Z6357,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7542 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4521 u96 96) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u12 Z1433 12),(R (R Z5394 u84 84) u103 103),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2321 109),Z6513,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7614,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z505,Z4662,Z505,Z505⟩,⟨Z1735,(R Z5566 u87 87),Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R Z6745 u68 68) u71 71),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3594⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5142 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1930,(R Z5735 u96 96),Z1930,Z1930⟩,⟨Z2731,(R Z6903 u70 70),Z2731,Z2731⟩,Z3824⟩,⟨⟨Z1307,Z5280,Z1307,Z1307⟩,⟨Z2197,(R Z6036 u70 70),Z2197,Z2197⟩,⟨Z3035,Z7243,Z3035,Z3035⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4544 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1488 93),(R Z5438 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),(R Z6570 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,Z7714,Z3373,Z3373⟩⟩,⟨⟨Z557,Z4707,Z557,Z557⟩,⟨Z1789,(R Z5603 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R Z6772 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3645⟩,⟨⟨Z943,(R (R Z5194 u84 84) u87 87),Z943,Z943⟩,⟨Z1983,Z5774,Z1983,Z1983⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6987 u70 70),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,Z3878⟩,⟨⟨Z1357,(R (R (R Z5316 u84 84) u86 86) u96 96),Z1357,Z1357⟩,⟨Z2236,(R Z6134 u71 71),Z2236,Z2236⟩,⟨(R u64 Z3057 64),Z7348,(R u64 Z3057 64),(R u64 Z3057 64)⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5483 u86 86) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2395 45),(R Z6620 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,Z7778,Z3462,Z3462⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5075 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1827,(R Z5658 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z6813 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3713⟩,⟨⟨Z1003,(R Z5223 u87 87),Z1003,Z1003⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5820 u103 103),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2975,(R (R Z7060 u71 71) u104 104),Z2975,Z2975⟩,Z4152⟩,⟨⟨Z1391,(R Z5347 u84 84),Z1391,Z1391⟩,⟨(R u12 Z2255 12),Z6208,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3087,Z7516,Z3087,Z3087⟩,(R Z4383 u87 87)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4620,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1592 93),(R (R Z5532 u87 87) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3536⟩,⟨⟨Z724,(R (R Z5094 u86 86) u103 103),Z724,Z724⟩,⟨Z1858,(R Z5712 u96 96),Z1858,Z1858⟩,⟨(R Z2651 u56 56),(R Z6849 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3760⟩,⟨⟨Z1165,Z5253,Z1165,Z1165⟩,⟨Z2160,(R (R Z5960 u68 68) u71 71),Z2160,Z2160⟩,⟨Z3015,(R Z7154 u71 71),Z3015,Z3015⟩,Z4187⟩,⟨⟨Z1415,(R Z5373 u84 84),Z1415,Z1415⟩,⟨(R Z2290 u76 76),Z6382,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7548,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4526 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5400 u84 84),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2325 109),Z6524,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z7623,Z3320,Z3320⟩⟩,⟨⟨(R Z509 u76 76),Z4672,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1752,(R Z5576 u87 87),Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R Z6753 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩,⟨⟨Z894,Z5151,Z894,Z894⟩,⟨Z1943,(R Z5742 u96 96),Z1943,Z1943⟩,⟨(R u62 Z2754 62),(R Z6946 u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3854⟩,⟨⟨Z1328,(R Z5287 u103 103),Z1328,Z1328⟩,⟨Z2210,(R Z6068 u70 70),Z2210,Z2210⟩,⟨Z3043,(R Z7266 u104 104),Z3043,Z3043⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4553,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1492 93),(R (R Z5455 u86 86) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6584,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3405,Z7734,Z3405,Z3405⟩⟩,⟨⟨(R Z562 u76 76),(R Z5057 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1814 u103 103),Z5616,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6795 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩,⟨⟨Z962,(R Z5199 u84 84),Z962,Z962⟩,⟨Z1993,Z5782,Z1993,Z1993⟩,⟨Z2893,(R (R Z7009 u70 70) u104 104),Z2893,Z2893⟩,Z3885⟩,⟨⟨Z1362,(R (R Z5322 u84 84) u86 86),Z1362,Z1362⟩,⟨Z2240,(R Z6148 u71 71),Z2240,Z2240⟩,⟨Z3062,(R Z7370 u104 104),Z3062,Z3062⟩,(R (R Z4314 u86 86) u87 87)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4587,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1553,(R Z5494 u86 86),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6654,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R Z7798 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5080 u84 84) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z6830 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩,⟨⟨(R Z1011 u24 24),(R Z5229 u87 87),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u45 Z2084 45),(R Z5831 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2987,(R Z7088 u71 71),Z2987,Z2987⟩,(R Z4159 u103 103)⟩,⟨⟨Z1401,(R Z5356 u84 84),Z1401,Z1401⟩,⟨(R u12 Z2261 12),Z6220,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3094,(R Z7523 u104 104),Z3094,Z3094⟩,(R Z4399 u87 87)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4627 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5536 u87 87) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6725 u68 68) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3542⟩,⟨⟨Z750,(R Z5099 u86 86),Z750,Z750⟩,⟨(R Z1868 u68 68),(R Z5718 u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u120 Z2659 120),(R (R Z6858 u68 68) u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3765⟩,⟨⟨(R Z1171 u24 24),(R (R Z5260 u96 96) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2176,(R Z5992 u68 68),Z2176,Z2176⟩,⟨Z3021,Z7181,Z3021,Z3021⟩,Z4202⟩,⟨⟨Z1420,(R Z5377 u84 84),Z1420,Z1420⟩,⟨(R u45 Z2297 45),Z6416,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3237 u61 61),Z7554,(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R Z4471 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4531 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1473 29),(R Z5407 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z6540 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7691,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z515 12),Z4683,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1760,(R Z5587 u96 96),Z1760,Z1760⟩,⟨(R u49 Z2527 49),(R Z6759 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5162,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1967,(R Z5753 u103 103),Z1967,Z1967⟩,⟨Z2787,(R Z6953 u70 70),Z2787,Z2787⟩,Z3861⟩,⟨⟨Z1344,Z5295,Z1344,Z1344⟩,⟨Z2214,(R Z6076 u70 70),Z2214,Z2214⟩,⟨Z3048,Z7309,Z3048,Z3048⟩,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4558 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1501 29),(R (R Z5459 u86 86) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u126 126),Z6596,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3437,(R Z7743 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z569 12),(R Z5062 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1819,Z5642,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R Z6800 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨(R Z986 u84 84),(R Z5205 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2001,(R Z5795 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2933 113),(R Z7039 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4138⟩,⟨⟨Z1375,(R (R Z5331 u84 84) u87 87),Z1375,Z1375⟩,⟨Z2244,(R Z6160 u71 71),Z2244,Z2244⟩,⟨Z3067,Z7494,Z3067,Z3067⟩,(R (R Z4338 u86 86) u103 103)⟩⟩,⟨⟨⟨Z255,Z4593,Z255,Z255⟩,⟨(R u29 Z1557 29),(R Z5502 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),Z6674,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3501,Z7819,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5085 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1835,(R Z5682 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R Z6834 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3735⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5236 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨Z2996,(R Z7100 u71 71),Z2996,Z2996⟩,Z4166⟩,⟨⟨Z1407,(R (R Z5363 u84 84) u96 96),Z1407,Z1407⟩,⟨Z2271,(R Z6261 u104 104),Z2271,Z2271⟩,⟨(R Z3101 u128 128),Z7534,(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z4419 u87 87)⟩⟩,⟨⟨⟨(R u12 Z463 12),(R Z4639 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6734 u68 68) u71 71),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3568⟩,⟨⟨(R u80 Z807 80),(R Z5109 u87 87),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u45 Z1873 45),(R Z5724 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2666 120),(R Z6866 u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3793⟩,⟨⟨(R u29 Z1255 29),(R Z5265 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z6008 u68 68),Z2182,Z2182⟩,⟨Z3026,(R Z7207 u104 104),Z3026,Z3026⟩,(R Z4211 u96 96)⟩,⟨⟨Z1424,(R Z5383 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3261 u128 128),(R Z7580 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4518 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z1430 12),(R (R Z5390 u84 84) u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2318 109),Z6497,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3270 64),(R Z7607 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4651,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1723,(R Z5553 u87 87),Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R (R Z6741 u68 68) u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5139 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),(R (R Z5731 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6876 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3800⟩,⟨⟨(R u93 Z1292 93),Z5276,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,(R Z6024 u68 68),Z2187,Z2187⟩,⟨Z3032,(R Z7240 u104 104),Z3032,Z3032⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4536 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1484 93),(R (R Z5425 u86 86) u87 87),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6556,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3353,(R Z7705 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z531,Z4699,Z531,Z531⟩,⟨Z1770,(R (R Z5600 u96 96) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z6768 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨Z936,Z5180,Z936,Z936⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5767 u103 103),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u120 Z2818 120),(R Z6964 u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3875⟩,⟨⟨Z1354,Z5304,Z1354,Z1354⟩,⟨Z2230,(R Z6092 u70 70),Z2230,Z2230⟩,⟨(R u64 Z3053 64),(R Z7345 u104 104),(R u64 Z3053 64),(R u64 Z3053 64)⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1506 29),(R Z5474 u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z6612 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3456,(R Z7769 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z580 12),Z5070,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1824,(R (R Z5655 u96 96) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R (R Z6810 u68 68) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩,⟨⟨Z997,(R Z5217 u86 86),Z997,Z997⟩,⟨Z2041,Z5810,Z2041,Z2041⟩,⟨(R u62 Z2958 62),(R Z7055 u71 71),(R u62 Z2958 62),(R u62 Z2958 62)⟩,(R Z4148 u96 96)⟩,⟨⟨Z1384,(R Z5342 u84 84),Z1384,Z1384⟩,⟨Z2250,Z6198,Z2250,Z2250⟩,⟨Z3081,Z7513,Z3081,Z3081⟩,(R (R Z4378 u87 87) u96 96)⟩⟩,⟨⟨⟨Z316,Z4612,Z316,Z316⟩,⟨(R u29 Z1568 29),(R Z5522 u87 87),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2474 80),Z6682,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩,⟨⟨Z696,(R (R Z5091 u86 86) u96 96),Z696,Z696⟩,⟨Z1846,(R (R Z5709 u96 96) u103 103),Z1846,Z1846⟩,⟨Z2648,(R Z6842 u68 68),Z2648,Z2648⟩,Z3756⟩,⟨⟨(R Z1119 u24 24),Z5249,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2157,Z5856,Z2157,Z2157⟩,⟨Z3006,(R (R Z7145 u71 71) u104 104),Z3006,Z3006⟩,Z4178⟩,⟨⟨Z1412,(R (R Z5368 u84 84) u96 96),Z1412,Z1412⟩,⟨Z2280,(R Z6370 u104 104),Z2280,Z2280⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7543 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4522 u96 96) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1443,(R (R Z5396 u84 84) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2322 109),Z6514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7618,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z506 u76 76),Z4663,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1736,(R Z5567 u87 87),Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R Z6748 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5143 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1936,(R Z5737 u96 96),Z1936,Z1936⟩,⟨Z2734,(R Z6911 u70 70),Z2734,Z2734⟩,Z3830⟩,⟨⟨Z1311,Z5282,Z1311,Z1311⟩,⟨Z2198,(R Z6060 u70 70),Z2198,Z2198⟩,⟨Z3037,Z7245,Z3037,Z3037⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4550 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1489 93),(R (R Z5443 u86 86) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6572 u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3375,Z7718,Z3375,Z3375⟩⟩,⟨⟨(R Z559 u76 76),Z4708,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1799,(R Z5605 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R Z6774 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨Z957,(R Z5195 u84 84),Z957,Z957⟩,⟨Z1984,Z5776,Z1984,Z1984⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6994 u70 70),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z3879⟩,⟨⟨Z1358,(R (R Z5318 u84 84) u86 86),Z1358,Z1358⟩,⟨Z2237,(R Z6136 u71 71),Z2237,Z2237⟩,⟨(R u64 Z3058 64),Z7349,(R u64 Z3058 64),(R u64 Z3058 64)⟩,(R Z4304 u84 84)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4572,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5488 u86 86),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2396 45),(R Z6624 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3463,Z7784,Z3463,Z3463⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5076 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1828,(R Z5660 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z6814 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩,⟨⟨Z1004,(R (R Z5224 u87 87) u96 96),Z1004,Z1004⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5823 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2976,(R Z7082 u71 71),Z2976,Z2976⟩,Z4154⟩,⟨⟨Z1394,(R Z5351 u84 84),Z1394,Z1394⟩,⟨(R u12 Z2257 12),Z6212,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3088,Z7517,Z3088,Z3088⟩,(R (R Z4390 u87 87) u103 103)⟩⟩,⟨⟨⟨Z406,(R Z4623 u103 103),Z406,Z406⟩,⟨(R u93 Z1595 93),(R (R Z5533 u87 87) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),(R (R Z6717 u68 68) u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3538⟩,⟨⟨(R Z745 u16 16),(R Z5095 u86 86),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1865 u104 104),(R Z5714 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2652,(R Z6850 u68 68),Z2652,Z2652⟩,Z3761⟩,⟨⟨Z1167,Z5255,Z1167,Z1167⟩,⟨Z2161,(R Z5964 u68 68),Z2161,Z2161⟩,⟨Z3018,(R Z7165 u71 71),Z3018,Z3018⟩,(R Z4194 u86 86)⟩,⟨⟨(R u12 Z1416 12),(R (R Z5374 u84 84) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2291 u76 76),Z6384,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3211,Z7550,Z3211,Z3211⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4527 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5402 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2326 109),Z6528,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z7625,Z3323,Z3323⟩⟩,⟨⟨(R Z511 u76 76),Z4675,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1755,(R Z5578 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z6754 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616⟩,⟨⟨Z895,Z5152,Z895,Z895⟩,⟨Z1945,(R Z5744 u96 96),Z1945,Z1945⟩,⟨(R u120 Z2763 120),(R Z6948 u70 70),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3855⟩,⟨⟨Z1329,(R Z5289 u103 103),Z1329,Z1329⟩,⟨Z2211,(R (R Z6070 u70 70) u104 104),Z2211,Z2211⟩,⟨Z3044,Z7275,Z3044,Z3044⟩,Z4251⟩⟩,⟨⟨⟨Z88,Z4554,Z88,Z88⟩,⟨(R u93 Z1495 93),(R (R (R Z5456 u86 86) u96 96) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6586,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3433,Z7735,Z3433,Z3433⟩⟩,⟨⟨(R Z563 u76 76),(R Z5058 u86 86),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1815,(R Z5627 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z6797 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3675⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5201 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1996,Z5787,Z1996,Z1996⟩,⟨(R u49 Z2895 49),(R Z7017 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4122⟩,⟨⟨Z1368,(R (R Z5324 u84 84) u86 86),Z1368,Z1368⟩,⟨Z2241,(R Z6150 u71 71),Z2241,Z2241⟩,⟨(R u64 Z3063 64),Z7390,(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (R Z4326 u86 86) u96 96)⟩⟩,⟨⟨⟨Z194,Z4588,Z194,Z194⟩,⟨(R u29 Z1554 29),(R Z5496 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6656,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,(R Z7799 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5081 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R (R Z6831 u68 68) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3722⟩,⟨⟨(R Z1014 u24 24),(R Z5230 u87 87),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u109 Z2110 109),(R Z5836 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2988,(R Z7089 u71 71),Z2988,Z2988⟩,(R Z4160 u103 103)⟩,⟨⟨Z1402,(R Z5357 u84 84),Z1402,Z1402⟩,⟨(R u12 Z2262 12),Z6224,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3098,Z7525,Z3098,Z3098⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4630 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5537 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6726 u68 68) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3563⟩,⟨⟨(R u80 Z756 80),(R Z5101 u86 86),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5719 u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u120 Z2660 120),(R Z6863 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3767⟩,⟨⟨(R Z1172 u24 24),(R Z5261 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2177,(R Z5996 u68 68),Z2177,Z2177⟩,⟨Z3022,Z7185,Z3022,Z3022⟩,Z4206⟩,⟨⟨(R u12 Z1421 12),(R Z5379 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2298 45),(R Z6418 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3258 u128 128),Z7557,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4532 u96 96),Z35,Z35⟩,⟨(R u29 Z1474 29),(R Z5409 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6544,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R Z7697 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z516 12),Z4690,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨(R u49 Z2528 49),(R Z6760 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5166 u103 103),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z1971 u104 104),Z5756,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2807,(R Z6954 u70 70),Z2807,Z2807⟩,Z3866⟩,⟨⟨Z1347,Z5297,Z1347,Z1347⟩,⟨Z2215,(R Z6080 u70 70),Z2215,Z2215⟩,⟨Z3049,(R Z7312 u104 104),Z3049,Z3049⟩,(R (R Z4272 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4559 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1502 29),(R (R Z5461 u86 86) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z6604 u104 104),Z2382,Z2382⟩,⟨Z3451,Z7748,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z573 12),Z5063,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1820,Z5644,Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R Z6801 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3689⟩,⟨⟨(R Z988 u87 87),(R Z5207 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2003,Z5796,Z2003,Z2003⟩,⟨(R u113 Z2934 113),(R Z7040 u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4142⟩,⟨⟨Z1380,(R (R Z5333 u84 84) u87 87),Z1380,Z1380⟩,⟨Z2245,Z6172,Z2245,Z2245⟩,⟨(R u64 Z3069 64),Z7495,(R u64 Z3069 64),(R u64 Z3069 64)⟩,(R Z4350 u86 86)⟩⟩,⟨⟨⟨Z264,Z4595,Z264,Z264⟩,⟨(R u29 Z1564 29),(R Z5507 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3505,Z7823,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5087 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R Z6836 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩,⟨⟨Z1101,Z5242,Z1101,Z1101⟩,⟨Z2138,Z5844,Z2138,Z2138⟩,⟨(R Z2997 u126 126),(R Z7101 u71 71),(R Z2997 u126 126),(R Z2997 u126 126)⟩,Z4167⟩,⟨⟨Z1408,(R (R Z5364 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2273,Z6274,Z2273,Z2273⟩,⟨(R Z3103 u128 128),(R Z7539 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩,Z4422⟩⟩,⟨⟨⟨Z466,(R Z4640 u103 103),Z466,Z466⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6735 u68 68) u71 71),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3569⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5116 u96 96),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u45 Z1880 45),(R (R Z5725 u96 96) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2671 120),(R Z6869 u68 68),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3794⟩,⟨⟨(R u29 Z1260 29),(R Z5267 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2183,(R Z6010 u68 68),Z2183,Z2183⟩,⟨Z3028,Z7209,Z3028,Z3028⟩,(R Z4212 u96 96)⟩,⟨⟨(R u12 Z1425 12),(R Z5384 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7582,Z3263,Z3263⟩,Z4502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22574 ok22574)
