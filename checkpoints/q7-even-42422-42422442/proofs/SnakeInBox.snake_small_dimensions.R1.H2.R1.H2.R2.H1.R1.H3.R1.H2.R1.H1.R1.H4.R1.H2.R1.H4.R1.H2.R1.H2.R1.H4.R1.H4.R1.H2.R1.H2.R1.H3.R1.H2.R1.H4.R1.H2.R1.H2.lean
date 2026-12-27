import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s32489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288799225069596) (lf 1108013062084804712) (lf 57349)) (node (lf 130304812884109) (lf 810734804009386014) (lf 130304812884109) (lf 130304812884109)) (node (lf 12617996332616565440534) (lf 9371810767442782191646) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675216444) (lf 5637783624) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 42333143932939) (lf 810740295393411107) (lf 1153029266142167052) (lf 42333143932939)) (node (lf 65424633258007) (lf 1135007171320184886) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 1144006672785145896) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 129752774836232) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 819754099167117364) (lf 9076843028238220197958) (lf 1269787)) (node (lf 4228309039) (lf 6641602571436743295004) (lf 4228309039) (lf 4228309039)) (node (lf 1908967) (lf 1135001672419557420) (lf 1908967) (lf 1908967)) (node (lf 3293515) (lf 138001863180308) (lf 3293515) (lf 3293515))) (node (node (lf 100617059377319) (lf 112155823800387) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181295691) (lf 1134992876326518812) (lf 7181295691) (lf 7181295691)) (node (lf 130857723298000) (lf 918833285667848244) (lf 130857723298000) (lf 130857723298000)) (node (lf 3342711) (lf 138001863180344) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1597575) (lf 878307490923020316) (lf 140753864188020) (lf 1597575)) (node (lf 96218744414351) (lf 92368640999464) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826971) (lf 1144001175227105310) (lf 1826971) (lf 1826971)) (node (lf 140204310257855) (lf 1144026463994544204) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6346382602072256233604) (lf 1134999473396146216) (lf 140753058463766) (lf 6346382602072256233604)) (node (lf 516157) (lf 112159850348620) (lf 516157) (lf 516157)) (node (lf 7852597349) (lf 1144006672785342504) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 1130493675819008012) (lf 3195173) (lf 3195173))) (node (node (lf 10551816850382935736334) (lf 1144013272338382900) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9371810785588483047582) (lf 783712102304301084) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68726792478765) (lf 819750794927980590) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391829) (lf 108862053597206) (lf 3391829) (lf 3391829))) (node (node (lf 31338833174565) (lf 138551552344142) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939107644646129676) (lf 756691604588527646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727329300565) (lf 864791189248278582) (lf 68727329300565) (lf 68727329300565)) (node (lf 3506559) (lf 891820486613844036) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630814725) (lf 1144003926019784732) (lf 91263223513096) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 94567664369708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241755165) (lf 6715398561528040243240) (lf 6241755165) (lf 6241755165)) (node (lf 2105537) (lf 139646433230932) (lf 2105537) (lf 2105537))) (node (node (lf 96217938927759) (lf 918841537910636588) (lf 9002947946860493013028) (lf 96217938927759)) (node (lf 1466523) (lf 138548129792086) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 810742497369554988) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 1098963530625744908) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 1144014371850010678) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 7527091322972686172188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590605) (lf 1144009971320029230) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408225) (lf 891802896575283236) (lf 3408225) (lf 3408225))) (node (node (lf 7046897705) (lf 138549404860502) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 6641611579735509680158) (lf 43435743043599) (lf 43435743043599)) (node (lf 65428660084791) (lf 1135007169977778230) (lf 65428660084791) (lf 65428660084791)) (node (lf 95668451541038) (lf 936857584546742342) (lf 95668451541038) (lf 95668451541038)))) (node (node (node (lf 13355835527) (lf 918841536971112478) (lf 140750642249736) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 864790094165835828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587295) (lf 819747495990444072) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 10402054152) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 864786790262095907) (lf 1108019656671526968) (lf 5570207763)) (node (lf 8389107741) (lf 711654509474201628) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 918828887084433452) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 936833944174329870) (lf 3506497) (lf 3506497))) (node (node (lf 99517145063557) (lf 1135012670153392192) (lf 99517145063557) (lf 99517145063557)) (node (lf 126457193447558) (lf 85767142047772) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114718383) (lf 1135002771931267118) (lf 17114718383) (lf 17114718383)) (node (lf 3178861) (lf 891803996086911014) (lf 3178861) (lf 3178861))) (node (node (lf 11745452171) (lf 774704907478728732) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 810734799982854174) (lf 5839167571) (lf 5839167571)) (node (lf 2105591) (lf 1135012667535769664) (lf 2105591) (lf 2105591)) (node (lf 9664315459) (lf 1062963871671484496) (lf 9664315459) (lf 9664315459))))) (node (node (node (node (lf 548871) (lf 774708756574732316) (lf 1071986464089030764) (lf 548871)) (node (lf 1062952877763674252) (lf 918821195066474526) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 778323) (lf 1134993975838048286) (lf 778323) (lf 778323)) (node (lf 9445872513900345131196) (lf 138546787287112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9887797121270128132100) (lf 819747502097350696) (lf 91263223513108) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 105562780581952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 918826689403387944) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 134150821412872) (lf 3391773) (lf 3391773))) (node (node (lf 1302683) (lf 107214463893556) (lf 1153055658985029712) (lf 1302683)) (node (lf 8523341871) (lf 7527046286976412385308) (lf 8523341871) (lf 8523341871)) (node (lf 15638241449) (lf 9372080991117006307372) (lf 15638241449) (lf 15638241449)) (node (lf 3457357) (lf 138004279394324) (lf 3457357) (lf 3457357))) (node (node (lf 127005875314855) (lf 112161125564492) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 1144000075715493916) (lf 13758980235) (lf 13758980235)) (node (lf 1990771) (lf 98961684283444) (lf 1990771) (lf 1990771)) (node (lf 3375485) (lf 138002668585016) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597587) (lf 89620667334684) (lf 891789696731021320) (lf 1597587)) (node (lf 1071952929991475342) (lf 92368641114152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056395) (lf 1134993975838244894) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 1144026463994642508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7527046286980775231620) (lf 783720904101576748) (lf 8707610890496253411364) (lf 7527046286980775231620)) (node (lf 1007679) (lf 1135019265948090444) (lf 1007679) (lf 1007679)) (node (lf 7315693637) (lf 7084333445201925619756) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 76974068793356) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459918) (lf 878307492667850806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1597507) (lf 9297942725255005323292) (lf 1597507) (lf 1597507)) (node (lf 13429720636300764741676) (lf 9297978763947629002798) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359063) (lf 138004279394326) (lf 3359063) (lf 3359063))) (node (node (lf 2751782921) (lf 5772050499) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323533) (lf 6420241643651337650206) (lf 130306155323533) (lf 130306155323533)) (node (lf 13724904574675183108148) (lf 9371810780636921724982) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 13086867491) (lf 1044942876092203076) (lf 13086867491) (lf 13086867491)))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1062940778772611080) (lf 1105927)) (node (lf 12282388627) (lf 810743600102408238) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 783718699776720936) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 1144052852273938518) (lf 3219847) (lf 3219847))) (node (node (lf 711647915559436422) (lf 94563771899948) (lf 1062940778772758566) (lf 711647915559436422)) (node (lf 2056347) (lf 1144052853481914492) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 819749695416352812) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 140746884603916) (lf 3211577) (lf 3211577))) (node (node (lf 1351843) (lf 918839888039215168) (lf 1351843) (lf 1351843)) (node (lf 112163408068740) (lf 819740900531290140) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 9298077843139431333934) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 1062939682415673380) (lf 3539297) (lf 3539297))) (node (node (lf 11342758052) (lf 139651063988310) (lf 11342758052) (lf 11342758052)) (node (lf 100949364644900102929465414) (lf 7527055295275178770462) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13798732086116386390070) (lf 105558754000960) (lf 13798732086116386390070) (lf 13798732086116386390070)) (node (lf 107214464483380) (lf 1062958374113345606) (lf 107214464483380) (lf 107214464483380)))) (node (node (node (lf 1188989884648439812) (lf 86867190505502) (lf 1071965570347876360) (lf 1188989884648439812)) (node (lf 103366241173668) (lf 98965710864436) (lf 103366241173668) (lf 103366241173668)) (node (lf 1585320401457348688) (lf 819747497601056808) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 91269867290632) (lf 3178765) (lf 3178765))) (node (node (lf 29139004465171) (lf 107214061240366) (lf 8707755023276515573828) (lf 29139004465171)) (node (lf 16980123837) (lf 6420223628153316507676) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 918828887621337132) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 1130533258372415502) (lf 3195205) (lf 3195205))) (node (node (lf 125906229502117) (lf 1144019866924638272) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 918820091125661724) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960233) (lf 9297978767246163886132) (lf 16040960233) (lf 16040960233)) (node (lf 3342701) (lf 1044926383417786406) (lf 3342701) (lf 3342701))) (node (node (lf 3020251173) (lf 864776900026302492) (lf 3020251173) (lf 3020251173)) (node (lf 46734814781461) (lf 7084369466302363254814) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105577) (lf 1135012667535818816) (lf 2105577) (lf 2105577)) (node (lf 9664380995) (lf 1130537660848177232) (lf 9664380995) (lf 9664380995))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297595318222876) (lf 1108015261108060268) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 86871083057182) (lf 3154468903) (lf 3154468903)) (node (lf 1827037) (lf 9298077834343338311710) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 138546787385416) (lf 2089087) (lf 2089087))) (node (node (lf 95117487743109) (lf 107213658587176) (lf 140751447654420) (lf 95117487743109)) (node (lf 135252212596902) (lf 1135012668878323776) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990891) (lf 92365419823144) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 17181138952) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 98961818411060) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 774704904257503260) (lf 12953575583) (lf 12953575583)) (node (lf 7315742795) (lf 810743596075876398) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 134150821412884) (lf 3457359) (lf 3457359))) (node (node (lf 127005875298439) (lf 1135019269370642508) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 6346436652957855711262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 98962489638964) (lf 16577896691) (lf 16577896691)) (node (lf 3473789) (lf 138004547862584) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1409359877) (lf 85767678877724) (lf 3758276616) (lf 1409359877)) (node (lf 3154485289) (lf 783720902826508332) (lf 3154485289) (lf 3154485289)) (node (lf 6510321749) (lf 6641602578033813061672) (lf 6510321749) (lf 6510321749)) (node (lf 17249067261) (lf 6443155534) (lf 17249067261) (lf 17249067261))) (node (node (lf 43432789794827) (lf 810742495423397932) (lf 1044925280483213348) (lf 43432789794827)) (node (lf 1548459) (lf 9664462926) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 783720899605282860) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 1130512367516958732) (lf 3244331) (lf 3244331))) (node (node (lf 1302673) (lf 100061195821110) (lf 1302673) (lf 1302673)) (node (lf 680003) (lf 7527082315773431414812) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 864786791738638382) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359067) (lf 138004682096662) (lf 3359067) (lf 3359067))) (node (node (lf 57727112241161) (lf 13087014996) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 774706002158518302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549861) (lf 918834385984782390) (lf 16980549861) (lf 16980549861)) (node (lf 107212853870620) (lf 1071964473856475204) (lf 107212853870620) (lf 107212853870620)))) (node (node (node (lf 4764803079) (lf 810737553727979550) (lf 127550328602632) (lf 4764803079)) (node (lf 31339638579221) (lf 918829991159496750) (lf 31339638579221) (lf 31339638579221)) (node (lf 8523620447) (lf 9371729708147047514152) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 85221547401228) (lf 3326211) (lf 3326211))) (node (node (lf 783713206178758790) (lf 107213927219244) (lf 8560181054193896308774) (lf 783713206178758790)) (node (lf 4362575917) (lf 6641539521041959993372) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 9371765739143089799212) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 738675560569667598) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 105558753960000) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 7527136358968959959068) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438291503) (lf 1135002771931119662) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260771) (lf 1130537657895387172) (lf 3260771) (lf 3260771))) (node (node (lf 15570641062) (lf 139646433230915) (lf 15570641062) (lf 15570641062)) (node (lf 1712209) (lf 783713203023888414) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 918839882737614912) (lf 17114783975) (lf 17114783975)) (node (lf 107215269789760) (lf 1098987171132375110) (lf 107215269789760) (lf 107215269789760)))) (node (node (node (lf 1188989886728839172) (lf 86867861594142) (lf 1044949469739221000) (lf 1188989886728839172)) (node (lf 1098981675319574692) (lf 1144013271063314484) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 827459) (lf 864783493874843688) (lf 827459) (lf 827459)) (node (lf 3162383) (lf 107762541953032) (lf 3162383) (lf 3162383))) (node (node (lf 46732801187861) (lf 107214061355054) (lf 1153030369411907652) (lf 46732801187861)) (node (lf 12684992669) (lf 756690504137375772) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 9371864818334892130348) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 1107970730014720014) (lf 3162439) (lf 3162439))) (node (node (lf 8412526037914533249156) (lf 10939383880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 9298077833243826683932) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927441) (lf 864790090944610356) (lf 16040927441) (lf 16040927441)) (node (lf 3309935) (lf 1071947981182058534) (lf 3309935) (lf 3309935))) (node (node (lf 3020201997) (lf 85771571331100) (lf 3020201997) (lf 3020201997)) (node (lf 12544200348022960848916) (lf 9297978755151535980574) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040507) (lf 1144019866924793920) (lf 1040507) (lf 1040507)) (node (lf 138549405024380) (lf 140751448268880) (lf 138549405024380) (lf 138549405024380))))) (node (node (node (node (lf 1597573) (lf 819740898585133084) (lf 1108016360619688046) (lf 1597573)) (node (lf 7449468967) (lf 783718703803252776) (lf 7449468967) (lf 7449468967)) (node (lf 1810587) (lf 1134993975838097438) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902398014) (lf 112156629123148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95118293049477) (lf 92365419733032) (lf 108856349229078) (lf 95118293049477)) (node (lf 31339772813353) (lf 9664381000) (lf 31339772813353) (lf 31339772813353)) (node (lf 1597603) (lf 1134999473396285480) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 85221546557452) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 98962489499700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 6715398554930970476572) (lf 17114325175) (lf 17114325175)) (node (lf 15906726059) (lf 9371756733043346669614) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 91269867290646) (lf 3244369) (lf 3244369))) (node (node (lf 8486322021408760414342) (lf 5772001347) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 756691603649003550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224480056519836713138) (lf 1135006070466150452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3383707) (lf 138005219033144) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 107212853477404) (lf 891802890870751240) (lf 2483134469)) (node (lf 167128854790184) (lf 94567664255020) (lf 167128854790184) (lf 167128854790184)) (node (lf 6241820749) (lf 774711500119310376) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 139646433230926) (lf 17249067201) (lf 17249067201))) (node (node (lf 9961448981879698046982) (lf 878307491996762156) (lf 7674737337554715590692) (lf 9961448981879698046982)) (node (lf 1564843) (lf 9664462932) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 810742495758942252) (lf 15638241445) (lf 15638241445)) (node (lf 3309873) (lf 1062934733606715404) (lf 3309873) (lf 3309873))) (node (node (lf 1581213) (lf 100062001127478) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 9297969746852769595420) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 95662746697774) (lf 15906676909) (lf 15906676909)) (node (lf 3490139) (lf 1130494776941264932) (lf 3490139) (lf 3490139))) (node (node (lf 31338833158153) (lf 139646433132611) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898083468) (lf 774706003098042398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 100062001217590) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 92369916657704) (lf 140750642249755) (lf 92369916657704) (lf 92369916657704)))) (node (node (node (lf 2617434119) (lf 864780749256523806) (lf 936856480001851400) (lf 2617434119)) (node (lf 64325255864357) (lf 95667176079406) (lf 64325255864357) (lf 64325255864357)) (node (lf 6376054815) (lf 7527082322370501181480) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 137998104625160) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 1144008871808360492) (lf 936857579513495608) (lf 14026940557)) (node (lf 4094074909) (lf 7526983236581629083676) (lf 4094074909) (lf 4094074909)) (node (lf 7986798663) (lf 864785692227010604) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 137998239203342) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 105564055797824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15436669122) (lf 864776896805077020) (lf 15436669122) (lf 15436669122)) (node (lf 17114718443) (lf 1144009971320127534) (lf 17114718443) (lf 17114718443)) (node (lf 3211625) (lf 91269867438118) (lf 3211625) (lf 3211625))) (node (node (lf 90068884478223274941366282) (lf 1144052852273938499) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 7084360459103108497438) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310323383) (lf 9371864829330008408128) (lf 140204310323383) (lf 140204310323383)) (node (lf 112159850332227) (lf 140750776918086) (lf 112159850332227) (lf 112159850332227)))) (node (node (node (lf 9597722763) (lf 1144003926154002462) (lf 6125057699778824273932) (lf 9597722763)) (node (lf 65424767508531) (lf 100065222443062) (lf 65424767508531) (lf 65424767508531)) (node (lf 843843) (lf 92364211814440) (lf 843843) (lf 843843)) (node (lf 3195157) (lf 114359611817992) (lf 3195157) (lf 3195157))) (node (node (lf 47830836371463) (lf 1135002774548742190) (lf 1153055658179723332) (lf 47830836371463)) (node (lf 4362592311) (lf 756690505747988508) (lf 4362592311) (lf 4362592311)) (node (lf 13282128667113555558440) (lf 94564443127852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342663) (lf 137999715434516) (lf 3342663) (lf 3342663))) (node (node (lf 88858040197222780681601030) (lf 13087014984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101424440460528091144) (lf 85768350056476) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17248919761) (lf 98961281581108) (lf 17248919761) (lf 17248919761)) (node (lf 3277173) (lf 1130538757541249062) (lf 3277173) (lf 3277173))) (node (node (lf 130303739125925) (lf 1144000076923781148) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 864777995511398430) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056427) (lf 112155421147208) (lf 2056427) (lf 2056427)) (node (lf 139651064135806) (lf 1071984265065775208) (lf 139651064135806) (lf 139651064135806)))))) (node (node (node (node (node (lf 90117) (lf 756694358065217564) (lf 1130538761970434152) (lf 90117)) (node (lf 846771849111306380) (lf 819742003264143390) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672278) (lf 918821190503039006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020088513050138345532) (lf 6443089992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 24740957888517) (lf 810740302842593320) (lf 7674584203072756809742) (lf 24740957888517)) (node (lf 65424633159703) (lf 1144014370574942262) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 918826688195428392) (lf 1990885) (lf 1990885)) (node (lf 3293463) (lf 138004547862536) (lf 3293463) (lf 3293463))) (node (node (lf 237595) (lf 878301994975412276) (lf 1153049061244076102) (lf 237595)) (node (lf 4228309023) (lf 6715389547731715719196) (lf 4228309023) (lf 4228309023)) (node (lf 15638257833) (lf 1144008871808516140) (lf 15638257833) (lf 15638257833)) (node (lf 3342667) (lf 108862053597204) (lf 3342667) (lf 3342667))) (node (node (lf 96218610196615) (lf 112163272949836) (lf 96218610196615) (lf 96218610196615)) (node (lf 5302214667) (lf 1144000075715477532) (lf 5302214667) (lf 5302214667)) (node (lf 140753462198480) (lf 918833286473154612) (lf 140753462198480) (lf 140753462198480)) (node (lf 3449251) (lf 108862053597240) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 107212853280796) (lf 140754334679156) (lf 1204363)) (node (lf 131403384938639) (lf 918826692624613416) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728715) (lf 86867861749790) (lf 1728715) (lf 1728715)) (node (lf 140203773386943) (lf 112156629188684) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7526974222789667537028) (lf 1144006672784883747) (lf 747687701855387684) (lf 7526974222789667537028)) (node (lf 499739) (lf 112159850397772) (lf 499739) (lf 499739)) (node (lf 7047258181) (lf 9372080988917983051816) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 747682759690207244) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777399830) (lf 1144013269854871604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 783712102706954268) (lf 1581121) (lf 1581121)) (node (lf 68726792429645) (lf 819750795330633774) (lf 68726792429645) (lf 68726792429645)) (node (lf 3424597) (lf 138001997414422) (lf 3424597) (lf 3424597))) (node (node (lf 22542605918217) (lf 139646433083459) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 756691605259616286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329300533) (lf 864791189650931766) (lf 68727329300533) (lf 68727329300533)) (node (lf 3539327) (lf 1130512371275055172) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 882796790993436680) (lf 11074117765)) (node (lf 12282405043) (lf 94567664451628) (lf 12282405043) (lf 12282405043)) (node (lf 8389369885) (lf 7084333443002902364200) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1144052852273938516) (lf 3162371) (lf 3162371))) (node (node (lf 96217938911371) (lf 94568939372588) (lf 1153035864822644772) (lf 96217938911371)) (node (lf 2056371) (lf 139647641436246) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 9297969755648862617644) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 1130537656284774412) (lf 3408183) (lf 3408183))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 819740899323330588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 918829987132964910) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 1130512369127571492) (lf 3473761) (lf 3473761))) (node (node (lf 7046766601) (lf 138546787303491) (lf 7046766601) (lf 7046766601)) (node (lf 61028197556239) (lf 6715398556030482104350) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975162455) (lf 1144014369366736950) (lf 69826975162455) (lf 69826975162455)) (node (lf 107214061830190) (lf 1130517868967493702) (lf 107214061830190) (lf 107214061830190)))) (node (node (node (lf 13356032135) (lf 107212987547678) (lf 936857579513495560) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 98965710766132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401457348688) (lf 819747496393097256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 16844505096) (lf 3227913) (lf 3227913))) (node (node (lf 3422740499) (lf 864786796906020910) (lf 140753998102584) (lf 3422740499)) (node (lf 12953559221) (lf 9297870667660967264284) (lf 12953559221) (lf 12953559221)) (node (lf 15638257863) (lf 94563637723180) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1044920335231418382) (lf 3522881) (lf 3522881))) (node (node (lf 125906229469349) (lf 1135012667535679552) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 85768350007324) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485231) (lf 1144009971320225838) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195245) (lf 1130512369261789222) (lf 3195245) (lf 3195245))) (node (node (lf 15772016811) (lf 783712106733486108) (lf 15772016811) (lf 15772016811)) (node (lf 5704933395) (lf 810734800788160542) (lf 5704933395) (lf 5704933395)) (node (lf 2023657) (lf 1144019866924728384) (lf 2023657) (lf 2023657)) (node (lf 13087408206) (lf 1130533262801600592) (lf 13087408206) (lf 13087408206))))) (node (node (node (node (lf 155659) (lf 878296495806578716) (lf 1130534364192292972) (lf 155659)) (node (lf 8707709974640019669132) (lf 86871082909726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778315) (lf 918821190637289502) (lf 778315) (lf 778315)) (node (lf 9445872513900345000124) (lf 139646433132616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95117487743115) (lf 864783491727163427) (lf 891820483057057812) (lf 95117487743115)) (node (lf 104465887019174) (lf 105562780631104) (lf 104465887019174) (lf 104465887019174)) (node (lf 1990887) (lf 9298077839840896450600) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 138005084798984) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 98966985883700) (lf 1153056760107286632) (lf 1269907)) (node (lf 8523341855) (lf 774704903049543708) (lf 8523341855) (lf 8523341855)) (node (lf 15638241449) (lf 6715425586424339398702) (lf 15638241449) (lf 15638241449)) (node (lf 3490125) (lf 129752774836244) (lf 3490125) (lf 3490125))) (node (node (lf 127004935774343) (lf 112156629106755) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 1134992876326617116) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 98962489589812) (lf 7986913395) (lf 7986913395)) (node (lf 3391869) (lf 127553751547960) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7158066364012550996100) (lf 85767544659996) (lf 891790796242665480) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 92368641196072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663131) (lf 1144001175227203614) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 9372081008709192351820) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7527046286980976582788) (lf 878297596391964716) (lf 8781397866791225835556) (lf 7527046286980976582788)) (node (lf 94905178124558540946620442) (lf 1144026465202847820) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7315693605) (lf 7527055302971760164908) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 137998104985612) (lf 3227943) (lf 3227943))) (node (node (lf 1302685) (lf 107214598111286) (lf 1302685) (lf 1302685)) (node (lf 565315) (lf 9371729701549977747484) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 7527136368864564609070) (lf 16980484331) (lf 16980484331)) (node (lf 3424599) (lf 129752774836246) (lf 3424599) (lf 3424599))) (node (node (lf 7046766631) (lf 13086933076) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629957) (lf 6641602572536254922782) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549875) (lf 100061330079798) (lf 16980549875) (lf 16980549875)) (node (lf 10939433027) (lf 1130531062973005892) (lf 10939433027) (lf 10939433027)))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 140748628738056) (lf 1006706695)) (node (lf 16308953267) (lf 819750799357165614) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 783718699910938664) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 1144052852273938528) (lf 3227907) (lf 3227907))) (node (node (lf 783705509597364358) (lf 107213927137324) (lf 1098969576328593446) (lf 783705509597364358)) (node (lf 9224227824150015983770) (lf 6198817663272125448220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 819749695819005996) (lf 7449944167) (lf 7449944167)) (node (lf 3277113) (lf 140754333827084) (lf 3277113) (lf 3277113))) (node (node (lf 1368227) (lf 918841539252813888) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 9297978754052024352796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324303) (lf 9371864819434403758126) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162467) (lf 1130533259848810532) (lf 3162467) (lf 3162467))) (node (node (lf 127554691580068) (lf 138549404860512) (lf 127554691580068) (lf 127554691580068)) (node (lf 100948774286038799349235726) (lf 783713201815928862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13798700558169410289718) (lf 105559559307328) (lf 13798700558169410289718) (lf 13798700558169410289718)) (node (lf 100066498052150) (lf 1130533262130511942) (lf 100066498052150) (lf 100066498052150)))) (node (node (node (lf 9740205152082650513412) (lf 107212987613214) (lf 1098987168514752520) (lf 9740205152082650513412)) (node (lf 1098981675319574692) (lf 98965710880820) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 193520556818512) (lf 9297978760649094119464) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195149) (lf 137999849668616) (lf 3195149) (lf 3195149))) (node (node (lf 46731190509587) (lf 918841538044854318) (lf 8781541999571487998020) (lf 46731190509587)) (node (lf 12685058221) (lf 6641584557038233780252) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 918828887755554860) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 1071941932995690510) (lf 3227973) (lf 3227973))) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 918820091528314908) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248936173) (lf 864790089333997620) (lf 17248936173) (lf 17248936173)) (node (lf 3162479) (lf 1130531060959739942) (lf 3162479) (lf 3162479))) (node (node (lf 3020251149) (lf 85771571232796) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 7527091324072197799966) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753999134952) (lf 1144019866924777536) (lf 140753999134952) (lf 140753999134952)) (node (lf 13087408214) (lf 1107999867945271376) (lf 13087408214) (lf 13087408214))))) (node (node (node (node (lf 1106053) (lf 810737553593761820) (lf 140753327317100) (lf 1106053)) (node (lf 3154468879) (lf 1134993977180651550) (lf 3154468879) (lf 3154468879)) (node (lf 1810643) (lf 9371864810638310735902) (lf 1810643) (lf 1810643)) (node (lf 69826975227999) (lf 139646433230920) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 95118293082253) (lf 918841537642201128) (lf 936838887815544854) (lf 95118293082253)) (node (lf 135252682399910) (lf 1144019868133081152) (lf 135252682399910) (lf 135252682399910)) (node (lf 1925315) (lf 1134999473396236328) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 17181925384) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 107214464008244) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 9297933718055750565916) (lf 17114341567) (lf 17114341567)) (node (lf 7315742763) (lf 810743596210094126) (lf 7315742763) (lf 7315742763)) (node (lf 3539279) (lf 138005084798996) (lf 3539279) (lf 3539279))) (node (node (lf 6715398561535624495238) (lf 1144026463994478659) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 6420223629252828135454) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 1135006070466052148) (lf 16443662515) (lf 16443662515)) (node (lf 3506557) (lf 130852286480440) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483101701) (lf 107212853395484) (lf 108856348950536) (lf 2483101701)) (node (lf 4362461229) (lf 810742500590780460) (lf 4362461229) (lf 4362461229)) (node (lf 6510321741) (lf 7084324435803647606824) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 138546787303502) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 25840603750407) (lf 819749701120606252) (lf 1062939679261130788) (lf 25840603750407)) (node (lf 1548443) (lf 138548129792078) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 9297942734051098345516) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 936833944040112140) (lf 3178801) (lf 3178801))) (node (node (lf 1581215) (lf 107214598209590) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 810733700068573212) (lf 1614019) (lf 1614019)) (node (lf 130307900154029) (lf 864786792409727022) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391835) (lf 138005219033110) (lf 3391835) (lf 3391835))) (node (node (lf 3825541157) (lf 138549404860500) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 7527046288075924013086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549813) (lf 9298077847537477845046) (lf 16980549813) (lf 16980549813)) (node (lf 89620802043934) (lf 1130534361507938372) (lf 89620802043934) (lf 89620802043934)))) (node (node (node (lf 1543626759) (lf 878300893987373086) (lf 129749620293640) (lf 1543626759)) (node (lf 64325255864371) (lf 95667175931950) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510338079) (lf 6715425583125804515368) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 108862054031430) (lf 3416479) (lf 3416479))) (node (node (lf 9731956877) (lf 1135001672419401772) (lf 1153049059096592422) (lf 9731956877)) (node (lf 4362575901) (lf 6715326497336932417564) (lf 4362575901) (lf 4362575901)) (node (lf 7986864231) (lf 864785691287486508) (lf 7986864231) (lf 7986864231)) (node (lf 3440955) (lf 747682759824424974) (lf 3440955) (lf 3440955))) (node (node (lf 29140078370853) (lf 107215269298240) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 864776895597117468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438094895) (lf 95663283666990) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309923) (lf 1130538757407031332) (lf 3309923) (lf 3309923))) (node (node (lf 15570641060) (lf 139651063988320) (lf 15570641060) (lf 15570641060)) (node (lf 44535523156041) (lf 9297942726354516951070) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 918839882871832640) (lf 17114783927) (lf 17114783927)) (node (lf 9664266275) (lf 1107994370387132486) (lf 9664266275) (lf 9664266275)))) (node (node (node (lf 1006739467) (lf 107212987695134) (lf 140751447654408) (lf 1006739467)) (node (lf 134153036538020) (lf 864791193677463606) (lf 134153036538020) (lf 134153036538020)) (node (lf 827427) (lf 9298023796645367906344) (lf 827427) (lf 827427)) (node (lf 3211535) (lf 138001863180296) (lf 3211535) (lf 3211535))) (node (node (lf 10182981059645083369476) (lf 95663954444323) (lf 8560226106682844512324) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 7527028272577902870556) (lf 16980091053) (lf 16980091053)) (node (lf 1908841) (lf 94563771990060) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1130538755930636302) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113556504708) (lf 13086867528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 9371864809538799108124) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936145) (lf 9298023803242437673012) (lf 17248936145) (lf 17248936145)) (node (lf 3342703) (lf 1130534359494672422) (lf 3342703) (lf 3342703))) (node (node (lf 7315234853) (lf 85771571347484) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879316) (lf 864777994706092062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072827) (lf 1135012667535917120) (lf 2072827) (lf 2072827)) (node (lf 138548129792067) (lf 140754334384208) (lf 138548129792067) (lf 138548129792067))))) (node (node (node (node (lf 1138823) (lf 878301993364799516) (lf 1130538762373087342) (lf 1138823)) (node (lf 7449468943) (lf 810740301567524904) (lf 7449468943) (lf 7449468943)) (node (lf 1827027) (lf 1144001175227056158) (lf 1827027) (lf 1827027)) (node (lf 14093884496544365527102) (lf 1135019264605536332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 112710479093893) (lf 107213658783784) (lf 17180327958) (lf 112710479093893)) (node (lf 35737953558569) (lf 9664462920) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 1144006672785244200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 85221546573836) (lf 3490079) (lf 3490079))) (node (node (lf 990895282651873420) (lf 107214464090164) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 7084333436405832597532) (lf 12819226783) (lf 12819226783)) (node (lf 9224444023324234301610) (lf 7084369475098456277038) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195219) (lf 16844783638) (lf 3195219) (lf 3195219))) (node (node (lf 8486322024707295297670) (lf 13086933070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344237589254090412032012) (lf 7527028273677414498334) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007157) (lf 1144013269855109172) (lf 2007157) (lf 2007157)) (node (lf 3408255) (lf 17181925432) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630618117) (lf 1134996726765027356) (lf 936838887815544840) (lf 4630618117)) (node (lf 167130062766124) (lf 918828891647868972) (lf 167130062766124) (lf 167130062766124)) (node (lf 8389369941) (lf 774711500521963560) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 1144052852273938510) (lf 2105597) (lf 2105597))) (node (node (lf 9961593105863866925062) (lf 107213927022636) (lf 9002902910864219226148) (lf 9961593105863866925062)) (node (lf 1564827) (lf 138548129792084) (lf 1564827) (lf 1564827)) (node (lf 16443613413) (lf 7527082324569524437036) (lf 16443613413) (lf 16443613413)) (node (lf 3326257) (lf 1130533258238197772) (lf 3326257) (lf 3326257))) (node (node (lf 1581201) (lf 107214598307894) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 9371756723147742019612) (lf 1613893) (lf 1613893)) (node (lf 16980484301) (lf 95663149350958) (lf 16980484301) (lf 16980484301)) (node (lf 3539291) (lf 90170355810340) (lf 3539291) (lf 3539291))) (node (node (lf 57728185999397) (lf 139651063988308) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806791) (lf 774706003769131038) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 100062001266742) (lf 2023543) (lf 2023543)) (node (lf 107213659177000) (lf 140750642962500) (lf 107213659177000) (lf 107213659177000)))) (node (node (node (lf 4764917767) (lf 864777994370547742) (lf 1044942872669356040) (lf 4764917767)) (node (lf 64325255864341) (lf 1135002773273673774) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523604047) (lf 810740298346299432) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 85221680726024) (lf 3547567) (lf 3547567))) (node (node (lf 114358941237388) (lf 1144021519279570988) (lf 1044943972181000248) (lf 114358941237388)) (node (lf 8389107765) (lf 711654508266242076) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 864785692898099244) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 882790748645785614) (lf 3375425) (lf 3375425))) (node (node (lf 99517413531813) (lf 105559559266368) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356253318) (lf 9298023790048298139676) (lf 13356253318) (lf 13356253318)) (node (lf 16040943791) (lf 95663954772014) (lf 16040943791) (lf 16040943791)) (node (lf 3228009) (lf 137999849816102) (lf 3228009) (lf 3228009))) (node (node (lf 11745468587) (lf 1144052856904466556) (lf 11745468587) (lf 11745468587)) (node (lf 1513254010252525640) (lf 810734799177547806) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1144050111280365750) (lf 105558754050112) (lf 1144050111280365750) (lf 1144050111280365750)) (node (lf 112163273441356) (lf 140754334302278) (lf 112163273441356) (lf 112163273441356)))) (node (node (node (lf 7453250302387237781643) (lf 1144021518340046878) (lf 7674584201973245181964) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 100065222492214) (lf 31339772698647) (lf 31339772698647)) (node (lf 843811) (lf 92364614467624) (lf 843811) (lf 843811)) (node (lf 3277077) (lf 138002668584968) (lf 3277077) (lf 3277077))) (node (node (lf 47832447049751) (lf 1135014320159031342) (lf 8560226107782356140102) (lf 47832447049751)) (node (lf 4362592303) (lf 9297915703657241051164) (lf 4362592303) (lf 4362592303)) (node (lf 13282128667113555558440) (lf 1135001672419541036) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375433) (lf 91269867290644) (lf 3375433) (lf 3375433))) (node (node (lf 88859811084653856798556166) (lf 138551552344136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 1134992876326469660) (lf 5302231115) (lf 5302231115)) (node (lf 17248886993) (lf 98962489540660) (lf 17248886993) (lf 17248886993)) (node (lf 3211639) (lf 140748629696550) (lf 3211639) (lf 3211639))) (node (node (lf 103915460010125) (lf 756691608480841758) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426781003799) (lf 864777995645616158) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 112155823800392) (lf 2072701) (lf 2072701)) (node (lf 711654505380560924) (lf 1130534363923857512) (lf 711654505380560924) (lf 711654505380560924)))))) (node (node (node (node (node (lf 548869) (lf 756690503801831452) (lf 140753058881640) (lf 548869)) (node (lf 1062952877763674276) (lf 864777999537930270) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 778333) (lf 86866653675550) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 138546787237960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 42333143932933) (lf 810740296400142376) (lf 7305793436785970806798) (lf 42333143932933)) (node (lf 93694038668630720082395158) (lf 105562780532800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 918826688598081576) (lf 1876163) (lf 1876163)) (node (lf 3326231) (lf 130852286480392) (lf 3326231) (lf 3326231))) (node (node (lf 253979) (lf 864790095440904244) (lf 1153052359779008582) (lf 253979)) (node (lf 8523341879) (lf 7084324429206577840156) (lf 8523341879) (lf 8523341879)) (node (lf 15638257833) (lf 1135001672419639340) (lf 15638257833) (lf 15638257833)) (node (lf 3391821) (lf 138002668584980) (lf 3391821) (lf 3391821))) (node (node (lf 127005338443943) (lf 112155958018115) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 85768350122012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753462165712) (lf 9298077846437966217268) (lf 140753462165712) (lf 140753462165712)) (node (lf 3187075) (lf 138001997414456) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 918841536836894748) (lf 140754334695542) (lf 1335435)) (node (lf 855780147877691534) (lf 92368641048616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056403) (lf 1134993975838162974) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 1144026463994560588) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7527046280383705464964) (lf 1144006675268616232) (lf 7674593222366639472676) (lf 7527046280383705464964)) (node (lf 1007677) (lf 112159850414156) (lf 1007677) (lf 1007677)) (node (lf 7047258149) (lf 6641611587432091074604) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1130494775330652172) (lf 3309861) (lf 3309861))) (node (node (lf 10551960982613777399822) (lf 1144021519816441908) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 783712102841171996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68726792429613) (lf 819750795464851502) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473749) (lf 114359611818006) (lf 3473749) (lf 3473749))) (node (node (lf 57727112241189) (lf 139651063988302) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 9297915704756752678942) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329169461) (lf 864791190456238134) (lf 68727329169461) (lf 68727329169461)) (node (lf 107213926793251) (lf 936856485035114564) (lf 107213926793251) (lf 107213926793251)))) (node (node (node (lf 13221601413) (lf 1144021518205829148) (lf 891803990382395400) (lf 13221601413)) (node (lf 12148170899) (lf 1135001673762045996) (lf 12148170899) (lf 12148170899)) (node (lf 16980353229) (lf 783718698971414568) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 138546787385430) (lf 3187075) (lf 3187075))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 1153049058962374692) (lf 96217938911367)) (node (lf 1400987) (lf 138548129792096) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 9371756731943835041836) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 1107970729880502284) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 105564055601216) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 819740899725983772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104127393965) (lf 918829987267182638) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490145) (lf 1044925283906158628) (lf 3490145) (lf 3490145))) (node (node (lf 57728185999369) (lf 138551552344150) (lf 57728185999369) (lf 57728185999369)) (node (lf 52232104501263) (lf 7084333437505344225310) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826975162423) (lf 918839882200711232) (lf 69826975162423) (lf 69826975162423)) (node (lf 98965710602275) (lf 1044943975603830854) (lf 98965710602275) (lf 98965710602275)))) (node (node (node (lf 108862792384647) (lf 89620801552414) (lf 1044943972181000200) (lf 108862792384647)) (node (lf 134702322573477) (lf 918833289694380084) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401457348688) (lf 819747496795750440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 90170355646472) (lf 3293449) (lf 3293449))) (node (node (lf 5570224147) (lf 878307492130979886) (lf 7674737355146901635140) (lf 5570224147)) (node (lf 12953559213) (lf 9371657643955939688476) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 94564443029548) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1130531059349127182) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 1135014321366990912) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 1134992876326420508) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 9372080992216517935150) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244397) (lf 936839992360697894) (lf 3244397) (lf 3244397))) (node (node (lf 8633859947400709554314) (lf 810733704497758236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 9297969747952281223198) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105589) (lf 105558888316992) (lf 2105589) (lf 2105589)) (node (lf 10939924564) (lf 1071971070926241872) (lf 10939924564) (lf 10939924564))))) (node (node (node (node (lf 286739) (lf 783712100156727324) (lf 1099008061853302892) (lf 286739)) (node (lf 1062952877763625100) (lf 86871082958878) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 680011) (lf 918821191039942686) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 6443155528) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95118293049483) (lf 864783498371137576) (lf 140750642249748) (lf 95118293049483)) (node (lf 1107989974220161190) (lf 105562780647488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892547) (lf 9371864816135868874792) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 135250333057032) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 107214463942708) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 774704903452196892) (lf 12953575607) (lf 12953575607)) (node (lf 1908905) (lf 7084360467899201519662) (lf 1908905) (lf 1908905)) (node (lf 3359055) (lf 138004547862548) (lf 3359055) (lf 3359055))) (node (node (lf 100617059360903) (lf 112163273048140) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 1144000075715575836) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 1135006070466002996) (lf 7852679219) (lf 7852679219)) (node (lf 3416479) (lf 138004279394360) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 107212853379100) (lf 108856348934152) (lf 1089541)) (node (lf 1071961176664227982) (lf 1134999474738790440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956932425629850) (lf 9372080983420424912926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 6443139150) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1171471) (lf 810742494416699427) (lf 1153012775078117412) (lf 1171471)) (node (lf 1564861) (lf 9664364622) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 783720898799976492) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 882790748511567884) (lf 3309863) (lf 3309863))) (node (node (lf 10671595665) (lf 107214598160438) (lf 10671595665) (lf 10671595665)) (node (lf 581699) (lf 6715425576528734748700) (lf 581699) (lf 581699)) (node (lf 15906726093) (lf 864786791201767470) (lf 15906726093) (lf 15906726093)) (node (lf 3490135) (lf 138004547862550) (lf 3490135) (lf 3490135))) (node (node (lf 31338833174537) (lf 10939531348) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 6715389548831227346974) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 100062001168438) (lf 16443662517) (lf 16443662517)) (node (lf 89620667826204) (lf 1062957274601717828) (lf 89620667826204) (lf 89620667826204)))) (node (node (node (lf 1543577607) (lf 783713199668355102) (lf 107756703383560) (lf 1543577607)) (node (lf 16308920467) (lf 864786795630952494) (lf 16308920467) (lf 16308920467)) (node (lf 6510338135) (lf 783718700582027304) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 16844546056) (lf 3260675) (lf 3260675))) (node (node (lf 783713206245908618) (lf 94568939520044) (lf 140748628885542) (lf 783713206245908618)) (node (lf 1548349) (lf 6346391615862070296604) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 819749696624312364) (lf 7986815079) (lf 7986815079)) (node (lf 3326265) (lf 85221680775182) (lf 3326265) (lf 3326265))) (node (node (lf 1400995) (lf 107215269249088) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 9371765730346996776988) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324271) (lf 95663149400110) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195235) (lf 1071946881670430756) (lf 3195235) (lf 3195235))) (node (node (lf 127554691580068) (lf 138546787385411) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 783713202218582046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114783987) (lf 1135012667535720512) (lf 17114783987) (lf 17114783987)) (node (lf 107214598701110) (lf 1071965573368102982) (lf 107214598701110) (lf 107214598701110)))) (node (node (node (lf 9740205152082650513412) (lf 86867861331998) (lf 1107994367903711240) (lf 9740205152082650513412)) (node (lf 134153036538034) (lf 98965710962740) (lf 134153036538034) (lf 134153036538034)) (node (lf 193520556802128) (lf 864783492264230952) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244301) (lf 10402332680) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465157) (lf 107214061289518) (lf 9002902928456405270596) (lf 29139004465157)) (node (lf 12685058205) (lf 6715371533333206204444) (lf 12685058205) (lf 12685058205)) (node (lf 16577781959) (lf 918828888426643500) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 1130534357884059662) (lf 3293509) (lf 3293509))) (node (node (lf 8412526040113757855906) (lf 112155286896675) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 918820091662532636) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960209) (lf 7527136372163099492404) (lf 16040960209) (lf 16040960209)) (node (lf 3244399) (lf 1062940781927301158) (lf 3244399) (lf 3244399))) (node (node (lf 7315234859) (lf 918820095554846748) (lf 7315234859) (lf 7315234859)) (node (lf 64327135043605) (lf 819741999237611550) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 105559559422016) (lf 2056315) (lf 2056315)) (node (lf 9664462915) (lf 1130538760359821392) (lf 9664462915) (lf 9664462915))))) (node (node (node (node (lf 1138821) (lf 810733699330375708) (lf 140754334613612) (lf 1138821)) (node (lf 7449468971) (lf 1144001176435408926) (lf 7449468971) (lf 7449468971)) (node (lf 1810635) (lf 86867190595614) (lf 1810635) (lf 1810635)) (node (lf 69826975227967) (lf 1144052852273938504) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 112710479126669) (lf 92365419511843) (lf 891803990382395414) (lf 112710479126669)) (node (lf 1107989974220161190) (lf 9664315464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990851) (lf 1144006672785195048) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 698136016963354636) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038606868) (lf 98962489376803) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 9371720694350722990108) (lf 12819292335) (lf 12819292335)) (node (lf 7449960523) (lf 810743596881182766) (lf 7449960523) (lf 7449960523)) (node (lf 3178833) (lf 17181925396) (lf 3178833) (lf 3178833))) (node (node (lf 8486322024707362447522) (lf 1144026468625399884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 6641584558137745408030) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 98962489655348) (lf 16577880275) (lf 16577880275)) (node (lf 3539325) (lf 138004682096696) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630585349) (lf 89620667432988) (lf 127550328324104) (lf 4630585349)) (node (lf 4362461225) (lf 819749699845537836) (lf 4362461225) (lf 4362461225)) (node (lf 8389402717) (lf 774711499716657192) (lf 8389402717) (lf 8389402717)) (node (lf 2105599) (lf 139646433149006) (lf 2105599) (lf 2105599))) (node (node (lf 43432789794823) (lf 878301994438541356) (lf 140748494667812) (lf 43432789794823)) (node (lf 2056381) (lf 139647641436238) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 9371729710346070769708) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 1044920335097200652) (lf 3211569) (lf 3211569))) (node (node (lf 12953313425) (lf 100061330038838) (lf 12953313425) (lf 12953313425)) (node (lf 1630403) (lf 810733700471226396) (lf 1630403) (lf 1630403)) (node (lf 16980484325) (lf 9298023799943902789678) (lf 16980484325) (lf 16980484325)) (node (lf 3440987) (lf 17181925398) (lf 3440987) (lf 3440987))) (node (node (lf 2751766537) (lf 138546787287107) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132620) (lf 774706002561171486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 9371864823832450269238) (lf 16443547829) (lf 16443547829)) (node (lf 86871082819614) (lf 1130537660042870852) (lf 86871082819614) (lf 86871082819614)))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 17180327944) (lf 2617368583)) (node (lf 64324987412501) (lf 95667175981102) (lf 64324987412501) (lf 64324987412501)) (node (lf 6376054863) (lf 7084360464600666636328) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 138005084799003) (lf 3449251) (lf 3449251))) (node (node (lf 114908697059469) (lf 1135014320024813612) (lf 891820483057057848) (lf 114908697059469)) (node (lf 8389140541) (lf 7084261378811794538524) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 864785691690139692) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 1130494775464869902) (lf 3506491) (lf 3506491))) (node (node (lf 88253503491431971867082756) (lf 105558888177728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 864776895999770652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538450182190) (lf 95663954755630) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3342691) (lf 140748495478820) (lf 3342691) (lf 3342691))) (node (node (lf 1400875) (lf 1144052852273938467) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 9371729702649489375262) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 918839883542921280) (lf 16577781943) (lf 16577781943)) (node (lf 13087408200) (lf 1130538759688732742) (lf 13087408200) (lf 13087408200)))) (node (node (node (lf 5033271307) (lf 1134996726899245086) (lf 1108013059601661960) (lf 5033271307)) (node (lf 1499191) (lf 100065222393910) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 9371810772940340330536) (lf 876647) (lf 876647)) (node (lf 3244303) (lf 108862053597192) (lf 3244303) (lf 3244303))) (node (node (lf 30238650327059) (lf 95663954616366) (lf 1153035866970128452) (lf 30238650327059)) (node (lf 16980091037) (lf 756690504540028956) (lf 16980091037) (lf 16980091037)) (node (lf 1621353597059760200) (lf 94564443078700) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3227975) (lf 140747891392526) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 13086916680) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 85767544750108) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248919785) (lf 9371810779537410097204) (lf 17248919785) (lf 17248919785)) (node (lf 3482023) (lf 1130537658029604902) (lf 3482023) (lf 3482023))) (node (node (lf 7315234829) (lf 85771571429404) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726246480931749908) (lf 7527136360068471586846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 1144019866924875840) (lf 2089211) (lf 2089211)) (node (lf 138551552508028) (lf 1062977065811017832) (lf 138551552508028) (lf 138551552508028))))) (node (node (node (node (lf 1204359) (lf 864780749122306076) (lf 140754334629998) (lf 1204359)) (node (lf 25841409253391) (lf 819747500822282280) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827019) (lf 86867861733406) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 112156629172300) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 112711552835717) (lf 1134999473395925027) (lf 891820483057057814) (lf 112711552835717)) (node (lf 35737953542185) (lf 138548129792072) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876069) (lf 92365419888680) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 137998104707084) (lf 3522847) (lf 3522847))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 783712101901647900) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 819750794525327406) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 107762541953046) (lf 3293523) (lf 3293523))) (node (node (lf 1384489) (lf 6443089987) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 756691604051656734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727329415253) (lf 9372080995515052818484) (lf 68727329415253) (lf 68727329415253)) (node (lf 3441023) (lf 891820483057057819) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483200005) (lf 1134992876326379548) (lf 1062939679260966920) (lf 2483200005)) (node (lf 1466419) (lf 94567664304172) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 774711501327269928) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 6443155540) (lf 17249050817) (lf 17249050817))) (node (node (lf 96216999387275) (lf 918828887084204067) (lf 8560226089090658467876) (lf 96216999387275)) (node (lf 2056383) (lf 139647641436244) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 810742496161595436) (lf 15906676933) (lf 15906676933)) (node (lf 3195187) (lf 1071941932861472780) (lf 3195187) (lf 3195187))) (node (node (lf 105563720745104) (lf 1135007169977540662) (lf 105563720745104) (lf 105563720745104)) (node (lf 46734412161093) (lf 7084369465202851627036) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980484269) (lf 95663954657326) (lf 16980484269) (lf 16980484269)) (node (lf 3318163) (lf 137999715598372) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 6443155523) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523106831) (lf 9297933719155262193694) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826975260759) (lf 1135007169977679926) (lf 69826975260759) (lf 69826975260759)) (node (lf 94568939913260) (lf 140750642700356) (lf 94568939913260) (lf 94568939913260)))) (node (node (node (lf 4765048839) (lf 878307491057238046) (lf 1062957271447273480) (lf 4765048839)) (node (lf 64324987297813) (lf 1144009972528431150) (lf 64324987297813) (lf 64324987297813)) (node (lf 6375989279) (lf 9297969753449839362088) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 137998238859272) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 810743593928343587) (lf 140750776483896) (lf 1543675923)) (node (lf 4094009373) (lf 711654508668895260) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 9298023798844391161900) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 1130511268139532302) (lf 3408193) (lf 3408193))) (node (node (lf 95119098552453) (lf 107215269396544) (lf 95119098552453) (lf 95119098552453)) (node (lf 126457193447558) (lf 9371810766343270563868) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114718439) (lf 1135002771931185198) (lf 17114718439) (lf 17114718439)) (node (lf 3309929) (lf 882796796832153638) (lf 3309929) (lf 3309929))) (node (node (lf 11611234443) (lf 711654512695427100) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 7527082316872943042590) (lf 14027432081) (lf 14027432081)) (node (lf 17249001717) (lf 105558888267840) (lf 17249001717) (lf 17249001717)) (node (lf 9664315427) (lf 1044949473161969744) (lf 9664315427) (lf 9664315427)))) (node (node (node (lf 1155085) (lf 774711505823563816) (lf 882782497342423052) (lf 1155085)) (node (lf 65424767508519) (lf 100065222508598) (lf 65424767508519) (lf 65424767508519)) (node (lf 942147) (lf 92365419773992) (lf 942147) (lf 942147)) (node (lf 3162391) (lf 127553751547912) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 1144009973803499566) (lf 1153035867104346182) (lf 10256632915856606773254)) (node (lf 4362592287) (lf 9371702679952213475356) (lf 4362592287) (lf 4362592287)) (node (lf 1621353597059530792) (lf 1144008871808499756) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3162443) (lf 10402332692) (lf 3162443) (lf 3162443))) (node (node (lf 88859811120682653817520134) (lf 139651063988296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181279307) (lf 1144000075715428380) (lf 7181279307) (lf 7181279307)) (node (lf 1153052362330144976) (lf 1144013269854912564) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 3252619) (lf 140754334040102) (lf 3252619) (lf 3252619))) (node (node (lf 130304812884133) (lf 774706006990356510) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426780905495) (lf 864777996316704798) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 112156629106760) (lf 68727329366109) (lf 68727329366109)) (node (lf 734173611149213724) (lf 1099005862830047336) (lf 734173611149213724) (lf 734173611149213724)))))) (node (node (node (node (node (lf 90119) (lf 878294296783290396) (lf 140754334580840) (lf 90119)) (node (lf 1062944631225090188) (lf 86871082860574) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 761931) (lf 86867861635102) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 6443139144) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 42334217805837) (lf 819747494782369827) (lf 936838887815544852) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 918839886764146752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 918826688732299304) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 138004682096648) (lf 3375389) (lf 3375389))) (node (node (lf 1286299) (lf 878307492533633076) (lf 1153049061915164752) (lf 1286299)) (node (lf 4228243487) (lf 774704902646890524) (lf 4228243487) (lf 4228243487)) (node (lf 1908965) (lf 1144008871808598060) (lf 1908965) (lf 1908965)) (node (lf 3440973) (lf 127553751547924) (lf 3440973) (lf 3440973))) (node (node (lf 100616656707719) (lf 112163272966220) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772262603) (lf 1134992876326535196) (lf 15772262603) (lf 15772262603)) (node (lf 140753327947984) (lf 9371864822732938641460) (lf 140753327947984) (lf 140753327947984)) (node (lf 3219847) (lf 114359611818040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 107212853329948) (lf 882782497342062600) (lf 1597579)) (node (lf 1071961176664260774) (lf 92368641097768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728667) (lf 1144001175227121694) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 1135019264605683788) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7527046286980976582794) (lf 1144021519011135528) (lf 8560036937906308562980) (lf 7527046286980976582794)) (node (lf 516123) (lf 112159850496076) (lf 516123) (lf 516123)) (node (lf 7852630117) (lf 6715398563727063498796) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 85221546852364) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572064459407374) (lf 864791194952532022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922748) (lf 783712103512260636) (lf 140750441922748) (lf 140750441922748)) (node (lf 68726792233005) (lf 819750796135940142) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539285) (lf 127553751547926) (lf 3539285) (lf 3539285))) (node (node (lf 3825541159) (lf 10939449428) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 9371702681051725103134) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936101522781798452) (lf 9298023804341949300790) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 107214463729699) (lf 1130517868833275972) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 13221798021) (lf 756694358199435294) (lf 936839987327189000) (lf 13221798021)) (node (lf 16308936883) (lf 1144008873016803372) (lf 16308936883) (lf 16308936883)) (node (lf 14832738461) (lf 7527055300772736909352) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 139646433230934) (lf 3195139) (lf 3195139))) (node (node (lf 6420178585566483398790) (lf 107213927120940) (lf 882796790993584166) (lf 6420178585566483398790)) (node (lf 2056363) (lf 139647641436256) (lf 2056363) (lf 2056363)) (node (lf 9003074085041038983332) (lf 7084369473998944649260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178809) (lf 140747891376140) (lf 3178809) (lf 3178809))) (node (node (lf 417827) (lf 107215269199936) (lf 417827) (lf 417827)) (node (lf 125358017388738) (lf 819740899860201500) (lf 125358017388738) (lf 125358017388738)) (node (lf 9298226494919463764140) (lf 918829987938271278) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3514795) (lf 1130531060825522212) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 139646433148995) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 783713201413275678) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 105558351347776) (lf 69826975031351) (lf 69826975031351)) (node (lf 98966986424372) (lf 1130531063107223622) (lf 98966986424372) (lf 98966986424372)))) (node (node (node (lf 1188972292462395396) (lf 107212987596830) (lf 1062958370958917640) (lf 1188972292462395396)) (node (lf 134702859460773) (lf 98965710815284) (lf 134702859460773) (lf 134702859460773)) (node (lf 193520556818524) (lf 819747496929968168) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326217) (lf 137999715434504) (lf 3326217) (lf 3326217))) (node (node (lf 115460667555987) (lf 95662343831587) (lf 8560181070686570725444) (lf 115460667555987)) (node (lf 12953559197) (lf 6346436651858344083484) (lf 12953559197) (lf 12953559197)) (node (lf 16577847527) (lf 918828887218683948) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 1062934733740933134) (lf 3178821) (lf 3178821))) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1144000075715379228) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 819754094670823476) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3309933) (lf 1130517866820010022) (lf 3309933) (lf 3309933))) (node (node (lf 1417261) (lf 819740903752515612) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 9371756724247253647390) (lf 16309182611) (lf 16309182611)) (node (lf 2007273) (lf 105559559405632) (lf 2007273) (lf 2007273)) (node (lf 13087408212) (lf 1098992668690514000) (lf 13087408212) (lf 13087408212))))) (node (node (node (node (lf 548883) (lf 783715955829489692) (lf 1130537662727225452) (lf 548883)) (node (lf 1433647) (lf 86871082975262) (lf 1433647) (lf 1433647)) (node (lf 104576584825608356753915930) (lf 918821191845249054) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 138546787303496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112710479093899) (lf 864783491928686632) (lf 1044943972181000212) (lf 112710479093899)) (node (lf 135252682399922) (lf 105562780729408) (lf 135252682399922) (lf 135252682399922)) (node (lf 1892515) (lf 92364748734504) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 138005219033096) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 98961684193332) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 774704903586414620) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 7527082325669036064814) (lf 7449976939) (lf 7449976939)) (node (lf 3408207) (lf 130852286480404) (lf 3408207) (lf 3408207))) (node (node (lf 127005875364007) (lf 1135019264605519939) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 9372080982320913285148) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 1144013269854961716) (lf 7986896979) (lf 7986896979)) (node (lf 3441021) (lf 129752774836280) (lf 3441021) (lf 3441021)))) (node (node (node (lf 872488965) (lf 89620667351068) (lf 91262015422472) (lf 872488965)) (node (lf 8781505959233624260750) (lf 1144006673993547816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 6420241649148895789096) (lf 1810525) (lf 1810525)) (node (lf 17249067261) (lf 138546787287118) (lf 17249067261) (lf 17249067261))) (node (node (lf 25840603750411) (lf 810742501865848876) (lf 936838887815708708) (lf 25840603750411)) (node (lf 1548467) (lf 9664381006) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 783720898934194220) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 891797947766325260) (lf 3326247) (lf 3326247))) (node (node (lf 12953313437) (lf 100066497560630) (lf 12953313437) (lf 12953313437)) (node (lf 614467) (lf 7084360458003596869660) (lf 614467) (lf 614467)) (node (lf 15906726061) (lf 864786791604420654) (lf 15906726061) (lf 15906726061)) (node (lf 3539287) (lf 130852286480406) (lf 3539287) (lf 3539287))) (node (node (lf 57728185999399) (lf 6443139139) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 7084324430306089467934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 918834385179476022) (lf 139104664576181) (lf 139104664576181)) (node (lf 85771571191836) (lf 1130533261996294212) (lf 85771571191836) (lf 85771571191836)))) (node (node (node (lf 2617319431) (lf 783715955963707422) (lf 108856349229064) (lf 2617319431)) (node (lf 1482805) (lf 95667175882798) (lf 1482805) (lf 1482805)) (node (lf 6510338127) (lf 9297942731852075089960) (lf 6510338127) (lf 6510338127)) (node (lf 3293443) (lf 10402881544) (lf 3293443) (lf 3293443))) (node (node (lf 783713206245908614) (lf 94564442988588) (lf 7305793449980110340134) (lf 783713206245908614)) (node (lf 4362575925) (lf 6420178592157042720796) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 9297978762848117375020) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 85221680791566) (lf 3359035) (lf 3359035))) (node (node (lf 1466531) (lf 105564055699520) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 864776895194464284) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 95663954706478) (lf 69826438291535) (lf 69826438291535)) (node (lf 3228003) (lf 1130534359360454692) (lf 3228003) (lf 3228003))) (node (node (lf 127554691580068) (lf 138551552344160) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644899552838074382) (lf 783713202352799774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880247) (lf 918839882334961728) (lf 16577880247) (lf 16577880247)) (node (lf 105564056191040) (lf 1130534361642156102) (lf 105564056191040) (lf 105564056191040)))) (node (node (node (lf 1188989886728839174) (lf 89620801650718) (lf 140750776483848) (lf 1188989886728839174)) (node (lf 134152566751396) (lf 1135006071808557108) (lf 134152566751396) (lf 134152566751396)) (node (lf 843877) (lf 864783493203755048) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 16844783624) (lf 3293453) (lf 3293453))) (node (node (lf 46731190509573) (lf 107214061338670) (lf 9076689904751377694788) (lf 46731190509573)) (node (lf 16980091061) (lf 7084306414808068325404) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 9298077842039919706156) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 1098963530759962638) (lf 3342661) (lf 3342661))) (node (node (lf 8412490009117514285188) (lf 112163272884296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 918820092333621276) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936169) (lf 864790089736650804) (lf 17248936169) (lf 17248936169)) (node (lf 3285391) (lf 1130533259983028262) (lf 3285391) (lf 3285391))) (node (node (lf 59926403964941) (lf 85771571281948) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879364) (lf 819742000042917918) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1024123) (lf 1135012667535835200) (lf 1024123) (lf 1024123)) (node (lf 13087408224) (lf 140751447654427) (lf 13087408224) (lf 13087408224))))) (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 1130537662861443182) (lf 1335429)) (node (lf 3154436111) (lf 774711504548495400) (lf 3154436111) (lf 3154436111)) (node (lf 2056413) (lf 86867861684254) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529118) (lf 112155823816780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 112711552868493) (lf 92369916264488) (lf 107756703383574) (lf 112711552868493)) (node (lf 35737953558581) (lf 9664364616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 92365419872296) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 1130481581190922252) (lf 3440927) (lf 3440927))) (node (node (lf 10478164998020038606860) (lf 98966986031156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 6641611578635998052380) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 9297969756748374245422) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 90170355646486) (lf 3211601) (lf 3211601))) (node (node (lf 8486285992611741450374) (lf 13086916686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 7084306415907579953182) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 1135006070466068532) (lf 16577880243) (lf 16577880243)) (node (lf 3359103) (lf 138005084799032) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1409392645) (lf 85768349966364) (lf 90163711868936) (lf 1409392645)) (node (lf 4362444841) (lf 864785696119324716) (lf 4362444841) (lf 4362444841)) (node (lf 6510321693) (lf 7527046293573482151976) (lf 6510321693) (lf 6510321693)) (node (lf 17249067201) (lf 138546787385422) (lf 17249067201) (lf 17249067201))) (node (node (lf 43433863667727) (lf 864785697394393132) (lf 7674728330355460833316) (lf 43433863667727)) (node (lf 1564851) (lf 9664381012) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 7084360466799689891884) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 1130531059214909452) (lf 3244337) (lf 3244337))) (node (node (lf 1286289) (lf 107214598225974) (lf 1286289) (lf 1286289)) (node (lf 1663171) (lf 810733701276532764) (lf 1663171) (lf 1663171)) (node (lf 15906676941) (lf 9371810776238875213870) (lf 15906676941) (lf 15906676941)) (node (lf 3473755) (lf 747687708499165220) (lf 3473755) (lf 3473755))) (node (node (lf 7046766629) (lf 138551552344148) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 774706002963824670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461493) (lf 100061195911222) (lf 139104664461493) (lf 139104664461493)) (node (lf 107212988088350) (lf 1130538759554515012) (lf 107212988088350) (lf 107212988088350)))) (node (node (node (lf 4764852231) (lf 878301993499017246) (lf 891820483057057800) (lf 4764852231)) (node (lf 31339638464533) (lf 95667175997486) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523604055) (lf 810740296735686696) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 85221546491912) (lf 3482023) (lf 3482023))) (node (node (lf 14026940559) (lf 1144008874291871788) (lf 1044942872669356088) (lf 14026940559)) (node (lf 4094074925) (lf 711654507863588892) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 864785692092792876) (lf 7449927719) (lf 7449927719)) (node (lf 3522875) (lf 85221681070094) (lf 3522875) (lf 3522875))) (node (node (lf 88255274378863047984037892) (lf 107215269314624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 864776896133988380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503516619794991923246) (lf 1135002771931168814) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178857) (lf 140754334023716) (lf 3178857) (lf 3178857))) (node (node (lf 3154485291) (lf 1144052854756982908) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 6715425577628246376478) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204310421687) (lf 9298077853035035983936) (lf 140204310421687) (lf 140204310421687)) (node (lf 112159850332195) (lf 140750777180230) (lf 112159850332195) (lf 112159850332195)))) (node (node (node (lf 5033287691) (lf 1135014319085289502) (lf 140753058463752) (lf 5033287691)) (node (lf 31339772796951) (lf 918834389206007862) (lf 31339772796951) (lf 31339772796951)) (node (lf 942183) (lf 918826688061177896) (lf 942183) (lf 942183)) (node (lf 3326223) (lf 138001997414408) (lf 3326223) (lf 3326223))) (node (node (lf 47830836371475) (lf 1135002771930857507) (lf 1153049061109858372) (lf 47830836371475)) (node (lf 1564735) (lf 756690504942682140) (lf 1564735) (lf 1564735)) (node (lf 1621353597059760168) (lf 1144008871808450604) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3293511) (lf 140754333843470) (lf 3293511) (lf 3293511))) (node (node (lf 30239724216359) (lf 13086933064) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532530700077023300) (lf 85767678967836) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906709713) (lf 918833285130944564) (lf 15906709713) (lf 15906709713)) (node (lf 3195253) (lf 1107976778201088038) (lf 3195253) (lf 3195253))) (node (node (lf 59926403915789) (lf 1134992877669023772) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426781003847) (lf 864777995108745246) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056435) (lf 9372081002112122585152) (lf 2056435) (lf 2056435)) (node (lf 139648916652158) (lf 1130533264412213352) (lf 139648916652158) (lf 139648916652158))))) (node (node (node (node (lf 1335431) (lf 864776894858919964) (lf 1130538762775740532) (lf 1335431)) (node (lf 61026049777679) (lf 864783497096069160) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056415) (lf 1134993975838146590) (lf 2056415) (lf 2056415)) (node (lf 140204310388959) (lf 1135019264605585484) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 112711552966797) (lf 1134999476013858856) (lf 1044943972181000214) (lf 112711552966797)) (node (lf 1405154423445291048) (lf 139647641436232) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 7315726437) (lf 1134999473396383784) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 738675560435449868) (lf 3178789) (lf 3178789))) (node (node (lf 34636696838159) (lf 1135006070465912884) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 7527055294175667142684) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478797) (lf 7527091332868290822190) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375445) (lf 138001863180310) (lf 3375445) (lf 3375445))) (node (node (lf 2751782949) (lf 13087014990) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 756691604454309918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329415221) (lf 7527136373262611120182) (lf 68727329415221) (lf 68727329415221)) (node (lf 3473791) (lf 891820488761327684) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630683653) (lf 1135014318951071772) (lf 140748494503944) (lf 4630683653)) (node (lf 3691421747) (lf 94567664353324) (lf 3691421747) (lf 3691421747)) (node (lf 8389369933) (lf 6641611585233067819048) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 138546787385428) (lf 17249050817) (lf 17249050817))) (node (node (lf 96216999387271) (lf 918828892922937388) (lf 8781587017975575740452) (lf 96216999387271)) (node (lf 1466539) (lf 9664462934) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 810742496564248620) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 1130534357749841932) (lf 3277107) (lf 3277107))) (node (node (lf 1335331) (lf 1135014320695902262) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 819740898920677404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906480301) (lf 1135002771931070510) (lf 15906480301) (lf 15906480301)) (node (lf 3375457) (lf 882795697320525860) (lf 3375457) (lf 3375457))) (node (node (lf 3825541129) (lf 13087014998) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806735) (lf 9371720695450234617886) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826975260727) (lf 100062001283126) (lf 69826975260727) (lf 69826975260727)) (node (lf 107213927612460) (lf 140754334285892) (lf 107213927612460) (lf 107213927612460)))) (node (node (node (lf 11208351879) (lf 107212987498526) (lf 1071964470836232200) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 819754097892048948) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523603999) (lf 9371756729744811786280) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 10402037768) (lf 3178761) (lf 3178761))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 140753058463800) (lf 3422724115)) (node (lf 8389107757) (lf 711654508803112988) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 9371810775139363586092) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 891797947900542990) (lf 3440961) (lf 3440961))) (node (node (lf 125905692598437) (lf 1135012667535654947) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457193447558) (lf 918820090991411228) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 1144009971320143918) (lf 16040911023) (lf 16040911023)) (node (lf 3342697) (lf 1130511269750145062) (lf 3342697) (lf 3342697))) (node (node (lf 15772000427) (lf 756690508969213980) (lf 15772000427) (lf 15772000427)) (node (lf 14027423888) (lf 810734799580200990) (lf 14027423888) (lf 14027423888)) (node (lf 2023669) (lf 105559559356480) (lf 2023669) (lf 2023669)) (node (lf 10939924558) (lf 1130531063778312272) (lf 10939924558) (lf 10939924558)))) (node (node (node (lf 24740957888523) (lf 783718705078321192) (lf 7305793435686459179020) (lf 24740957888523)) (node (lf 65424767508503) (lf 100065222590518) (lf 65424767508503) (lf 65424767508503)) (node (lf 106994141370981130044981282) (lf 1134999473396187176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211543) (lf 138004279394312) (lf 3211543) (lf 3211543))) (node (node (lf 10256777044238822162438) (lf 1144021519413788718) (lf 9003056051943247773766) (lf 10256777044238822162438)) (node (lf 8523358271) (lf 6420241642551826022428) (lf 8523358271) (lf 8523358271)) (node (lf 1621353596925313064) (lf 94564443144236) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3244363) (lf 16844783636) (lf 3244363) (lf 3244363))) (node (node (lf 88859811120685952352403462) (lf 112163272900684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996939) (lf 85768350105628) (lf 5167996939) (lf 5167996939)) (node (lf 140753462198504) (lf 918833285265195060) (lf 140753462198504) (lf 140753462198504)) (node (lf 3309943) (lf 107762541953080) (lf 3309943) (lf 3309943))) (node (node (lf 130303739076749) (lf 783713206245113886) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672326) (lf 9298023791147809767454) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366077) (lf 1135019264605519944) (lf 68727329366077) (lf 68727329366077)) (node (lf 711654507528044572) (lf 1130537662458789992) (lf 711654507528044572) (lf 711654507528044572)))))))
set_option maxRecDepth 524288 in
private def p32489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19941b990b7245e0d7c27884e9214a474486085e50b09199619a90bd038601b433386650db21cf43af86ad22fe420c85f84e906bd420e85e806300c242949149082a45f42f403191eb214a4744860522d87fe48ae207872b8e561e0c39a522989a247ca913c4a323eb132c27c50b9a17240ec85e836d038647d433386d90ebe42f426784fca3eb014485e836d038647d20fbc66703ee13e2912c1f70ccd488e8d68066a443019c0fa866504721cf435c520589c6473a005c00b0175136e0d6804f09b648128c1c45123050036269800ca187143c2ab47638f0e1d8a85ed0c32179487e0d680ab84fa02ac03846718f0a19c23b6c77d0ed91e060fa84a9072e484a3a6c6a704711b3e068820f04711a1635786d90ee5172e3cc86cf0555003628785cb0ef61e043c386d90e9a1a1423f800d01fd47ce0a181a923e5487626a83c706a9486e05b919ca43301b48d6921784f647da8a8c14b22a14816038858b0b964814357434d86660d328cfc0bb0cea1bd2353d19f0d4d19f63c2867ca42b11cc237827b02f9482e199920a80e3050c03852138a1e14a2908c48d091e00aa8f4c32d050647648fb91e90ded483e028806c8dd31ba43c3866100d9483619a84b3241701141d6834aa4130cd4270835ea3eb47d403652078b9a126a902c6d90f01480e3c3874d08fd06660a58198a403198403451b98286013c038c4db237101be037800100e147fe10c8556a3fb0cac01a8342a3f71a2434a51f983c60b2a8d4d1a90dd147de0a184dd02f9430e2f490c28aab143c2aa51f58062421a8f7c14304f605f48f786a6a3e7085c0bd51f1841e03428f7c7850cbe01ba8f6c6f723d205ea8edd1db0d5d474613d825b015647428f5c013004213041a651e98e7a1ab28f3c6f723ce13d2248c4910acd479e39e875ca3cb13ec1aa91950ead478e10c817aa3c3018c8ad51df8b22130424d51dd850647428edc6d90ebe13da83dc033005e41ea8ecc4d907fa0d5a8e4d1c900a2475e3ae806d05271cf4332429185220adc149403d828200f28e8c14323a119d63be8674a3ab050c0d6817b23a746b403651d189a201640be51cf866a0d62340c76f0d010d76030835c84e70584137c273055e09ba8a8c06322a135ce8e78d7305be32da8e7c2d5059e0b4466151cd882e104418c8628a397174c8bd416b8292010c0b551c9899e13ea8e3c4c502e5471603c80a0a3870c5414541f78db21d7a0abc141007207dc0ab46d785561b9436b479d85121e74362c7830d890776102820d03ba028a8e0c079014546fe086810701451dde3c38776a37b01e406451bb829a0774015519d80a246728dcc27d02f946de00f849aa36b13741aac32d06a946ce196805d06ad1de63b78778a3630acc1628202a35f052c275849aa35b033432f51ab80d61a8635091a98f0e19828d3c75b0d6f1df435b51a589f2468e0bd91a1819a1d5a8cfc7850d654676196835500d61bc637887850cbd466e1ba83691ced1e2e7cb82571e251c8e3c187228b2b126c2fb85950859194e3c5865323331d04233519785a60c921a0c32b068146563c286f0a32705040ab51918656128c1b78340807b095c252803d02b102ae14f86a70f0a1b1a053c461063e18aa00ac0a7002a02aa8c7c105060e02dc092518d85be149c30143a38e8a1d1c370439d873a101c1d1518b8862118a8c4c403230f195434b460d888a1832324c5f30c1618342c884bb0935191e00886490c8d46162fa85cd0c52106c2cc518388d2186c8c0c7970e7d45fe26584fca2fb12940ab517b8632189a8bcc24b059545de121828ca2eb45b4364462d8bea18b2365c76f0d9545ce1998149008e00aa1d5c4bd07560d1a8b8d17109f519e63c386788ed71e143b54eed9dda3bac2165171a2da1d628b7c4c5008e0d2a376c73d0dd945b63c386a0a2d7138c1b0407b821a01ea1adc33506b545a627882268b27099426185930b7145860ae802a8d27458434951678a9208aa8b2c3cb0d33195c34c511b8af20c9a32ec65d0d251c4688d8710833717d40cd84eb09de18b28b1c14b033545863cc873ea2bf076c1154361866a0d828aed14908d1456e19a84f106c1456631b862f1be5455e375866d8efa19b2386c7990e1919ee3b7867a8ecb1df43b251558be618328a9c7870dd145462788198a29f1cfc394c7990e51453634487408caf195c388465d8cba452e39f8468a29344643a0472d8e8e1cb232ac6550e55450e8a18c0102722b928a1c1332285451e172912ea28b1b043c1868aa28704ac5ae46278bea189a8a0c4fb227f1ba43c38758a27b042408680c8a2771b043c1878ea273076c11351378cb21e4a89ac07d0a3a44ba899c7970f1108be14a82bf045d44c60a6814f059544be0ed8208a25b17cc17985450c1d1b8e2f786e2a257447419251298dba1a263c68688a24f056c175820286730cdc19c842ca24b0f842015123848644860ed82eb0595447e08184430229447688c86dc8e972a5405b8a068dc7110c30040cf8d3e03363c286a68037033400d80ce8cb7196c37146458c8a1d2c23f511b8eea1e7a88cc78d0f15445e36d91158f321a4a889c7a10d371d1c34d47978f321e5a888c07d0411443e17582048d1f1e5c3cc86da8cb31964347446d820610dc169811488d7041422982fd02451016236840508d5443628d82c50859) (ReplayFast.packedGroup 6 0x4ac60309122a52712e4949520b87da482a3c2c0350f0949fe262927ea16f017c85b52af81ea191a0fbc1f7252d4ab6021816e8f33197c33e80cd0cc2050c92d827b01ba11e40bc879901f94aae12b8154a55313149494159836a12bc12e80670d420562953c197217e0662916c44d07c248b2952c4a524bd4a8e94f806aa54301bc94fc2930eba13f294ec6b704714a6e267836d006612949415299894a132c8b8925ea52f00bc025806aa52b013c3325293808e0d32948c02f09964a0a947c06d0cc245b492f528d87160d02945c4f925131d74943c29300dd4a162519283a3ae13e21a1c4a30685479626583bb23c94a0625b927f808a1d3a1a1c343068210e41f0839f24fb1c24381524d838e4932332c4d70cc949ee32f8066a4e3096493852798526019a93bc38b24eb12c41a0527389c60d72938c4af02b149be26a802f077646721c3c3870a3549b6121828ea2eb45d414f526b80d646b40bd526989e2065a933c4d500a200bc1dd92658de20d52931c04b23c61bc63788068a4c30da427c5141a2820d0292fc03903e2464a92ec03f04ae056292dc05904f640ea38dc3f30e461c6a92cc4c302e1495e1218315051d469e11c91a709f949562408360a4a70bac8975251812e0eca927c4b902dd493627284b9249706640cb8171217e05ba924c4c502e1491e15c8208a48b13140b751a189a24682361c4d1036205ea1dcc6c305110ece1d984150771490e29f8580a483088c2759162a16f088c85b51e9a3d2463291fc317051d039e2ed83e70b2e039a07ec0dd01f948f639f8466a4770c34193523980760e4c8f7523788ce48d637e8740a3df0f6c38b871522a646548f7519f80ae478c10d919ea46713bc0cb523183c6126a8f3d1e706a948be10d8556a453086c5294737834e1cda8abc4a900e600ec0fa808922ae0d0290fc3912321487624f84f4a173015485c51a1a342475290bc5170e79485625084faa31b00ec8c6520b895a0d0a858c21702f51b2e365801089ff13fc05d50a7a14e42c40d590a28ceb11bc1a044ff8cea192a27ec4ff08de13f2379c6f306a947ce23081288713046c09e407b871201ea216cf411e8610b2117c315045d47be1a0846f06a947a689f91c8a34346848e451dfa392128c01f875922a60d0a8ecc4cf06a9475602a821709a205ea8e4c4a309f146960f582510d6146361c99190a2fb128427f450b8a16178c2f385990935443618a828ca17347dc26e82170df21abc0bd50a78382069c85350b789d6065a857c67b00211e6605786468f1b10dc2334787809e47523c2c36d23911e0e0d691ee8efb134485b4775893e42f23b7c4d121711d7e26890ae8eab13543af4753809e487a0cdc14b03351d462fc910c8e9f0ccc8d244db84fa136a3a3c04f23e51d1602c92148e7b0ccc8ef473b80ba47a239cc32d23b11cde02e92168e6b05048be46e58bde463208ac103022904860828120824b041409246058bde18120aac14102a905660a08158822f040c08b41198206046219fc32b067d0d161958344824f04140934123820a048a0bfc14302fd05e60a1817886af0cb41ab417b828605ea30ec5f10c3918662f886188c2f17c430b46018bde18021a9c32d06a5180e2f786028c3717c430d469d8dca1a72348c6e50d211bfe3a386fe8e171d1c3a246d98e8e1c2a328c6d90ca11b3636c86cc8d771b6435d46778db219da333c6d90ccd1b5639e86d48d7f1cf435f464f8e7a193a37bc73d0ded1a0e39e86828cdf1cf433747098eea1c22360c7830d811bf63c686fc8d631e3435847058f1a1c12380c7990e0119363b7864c8da71df436941d98efa076238cc77d0e310f963c383e484831e1c120466b8f0e19aa368c7850da1190e3c2864288ff1d5423f47338ea611fa398c75108fd1c763a7847e881f1cec207471b8e6a103a381c737081d1c06398840e8dff1ce420746fd8e66103a1f2c71b07c91b5638e83e4870b1c0c1c246d38dfe0e12368c6fd07091afe380838485571b5415546bd8da60aaa358c6d10555090635e82408c9b1afc12041d98d620762008c64d0021192e32580108c87190c008464f8c9e0042328c651002147de26e805d077a0d528f6c4e9239d478e02b921ca3a301748fb435d866a0d728e3c149238d055e2558156a36b01748da460d8be618328c7c45d231d00f60dd803c87570ccc1d540e78216039a2ccc5f70b3107960a681e48c4b17d431246298bea18a2315c5f50c55065e0a58196832b052c0ca411b820e046a0b9c14902e505c60a4817082db05240b6416f829205ba0c9c14b03250d2619983488a3717e428d460b8be6182a304c5f30c11181e2f9860682530424094460f8be6183a371c2e10dc50d2e199834a868f0ccc1a340a78bea029a8b7c33322dd44b6222912ca34b0e9c1a551a3857e0ae4146420d805612340cb417d89a2050c852817c840f081c158820ca16f06ac85b512389d20d82860c4bd241542fe18a91228d5f1b6435750bd838213e285cc1ab028645fc10c91a2a16f050c10c91a48e5706bc8e84403881e1cac20150af835e01c4852d1a109f51bce32386f286b313b41ac509387de1d04390c78d0e41421e01a806ca107047409e434386560d0a81dc14302f91d7e0a1921d043e47b2332c14323c50d7e85c903b210e00c48578335217a070c2799093009a)) (q (ReplayFast.packedGroup 6 0x483e46182b3058a082408582bb021a483c9ae88bf26f208ac113814b00560ccc9af936d01ae1efa9afceb91e924d7c0da8e80a6f34d74085810d11564de49b790091e9208647b6814b005612340cb819d26bd4dbe455810d02120344085810d26ea052c015833326dd4de6455810d02123af49bbc21b01a23a529aed37726ba3ae2907c8c305660b14104842b02160aec20c810d076e0ccc015814b044e4da49ba88ab26ee483c75c537783e207d47a45375a6ea086c10b8f70a6eb10ac2108419084e3b4c10c8eeca6d3043408480d0a41f3a8c74a8e9f042e07cc4555171821604349b448c3a41e0acc162820922e210ac0858419021a230c0f981f51d3e05248b9802b076e3ab419a84851d5e05bc0ce937526da3acc1b1896ea6eb07d419a8eaf021a042c0f98e9f22e63ab420c842b076e3a8c16282bb26ee089474a9375042e149c475537780ba137472b803506ce4dca9bacea3058a0acc15d8419044a3a5410b857322aa23ea9b9c10d02120344107926aa6d305bc0a484850055230e15982c5041245c49079369083210ac1db88c3227a22fc06b936ca6e30bf419248bf8216043445f88c100554db69b6839507223ab29b6ceb3072e3e92461c2c502160aec0868109044a22ac9b7802b118621249b688bea6df042446288c110964db605b8edb072e3a529b5d36b033e06d4734536b9e6e06a4732536985660b14104810d02160ccc015848722e210ac20c834b076a4dac9b481b7033e15c47b4536b821a042c8b98f3726ce04340858333005645cc15d93511da2085c4555369821a042c199802b10fa45cc2b881cca6cf035c89e520f85660b1410491710856042c20c810d1d723db49b3802b0292121c2478f49033e4da47d683611f920d2c1da920f0d5245b49529360a6d30acc16282091eda05247a4819f1d7207c443e92bd0d3e03349078fc922d60732907c10d0212137402e920ea6cf0acc162820922e23db475c810d02120ccc19a8fad1f9200ec26e805d26d23d240f884b1033e464c9b3869ea6d33db419a8fc900ba13741998fad00761214086810902de0674740836700d6197c9b3c0cd241f42c40bd91f11dcd45c6215810b083204340a5802b06660cd424283b722e23ae47d68fc90076483c7a4816f033a071c7408ff506e601449b2c4cf2509483e1998fad007607c446083931fc2483c9b0c5711fe94d7e1998fad096200ec19a8fc91d020d9c9b0520f866a3f241998fad06ca06dc39a86a50526483c7405171883210ac19983b7066a1e140f984ab11824d7c7568eaf00824d9475a84cf06ca06dc8b88734a6cb10642158333076e07cc460935f1d5a0e449b1c5711d654d7e1998397072a4d7c7d2536180a24a3a9afc3330ae63eea3c2c485066a0ccc3c281f511820e5c79f8f9f02de071c7388fa906da22ea3c2cead1d5e3a7c254816f033a071c72b87851d6922ae085810d115622a4015535d83e63a7a9add3590386395a9acc4cb2517043408591731d5a395c1b9928aa6af060c0c28360a58b021c08b45378a5a14dc24d439f87aa10cc0438117258a0e7a9aac4352256180a98cc63b26314d4e31d82f508924cd48aa85ab26991b7e36286dea6a305340a58224a69f11442f88103086e1bf21cfc433073d4d3629a852b09354d2e2d785b709354d2629d83b6a68f06048e181d1057e15bc1135345a29a119a9a1d14d08d14d0604d811aa67f049499ec69308cd4cee2288453180141c6879907106ce43ea99cc36306e2413a99bc18104514cd617a860a845b112498c4229845a0ae411446e58866457437253338a760eba998c3e10e014cbe0c08290a6531584994532d83024cae8d18226a6530c743155327898605ba992c2e922a94c7e22f830b0b8e4c7a986d30d0f1d4c8e185845f0c3509863608260a64312fc0b7425f85ba4b242d286910f2a4c6a0f4c1e904bd4c7e07d861d2226049a8b3c0ad22cd05b625f816ca63b174c314531b8a4e10fc302531985ea455298bc43f0dc944ee2d2913aa62b18d4989c56123954c4628681d2873f0dec1cf530f8b66182a986c72307e54c2e0c691c2a61314e4297849aa60f0bfc30c530585b61694300408b8122022a981c15b04d1022e045802aa603090c13652ff883a0ed297ec4bd06994bee37f8792a5f316ec14852f78db20e6297ac37b073144ee16d913b0c014bce3628696a5e3158418e822700be08aa977c7970c351c9e3488726a5db117405b8126a5d70b84221851d0c054ba60ad826aa5cf166c13652e580be00aa971c53d22a94b863858462a5bf14fc04b82088d331a641e652dd8616186496dd11302491c4e05b845d0be2154c1e6870f0e26195c37e869d0f3e049c1fd861ca5b301f428e8208a5af154c30d52d588ba03ec1a89165024d44ee89d82628e23186c38883cca5a70afc10252d1a4564b32967c30f04554b3622d83510b8e0f841ff52cb8b8e1862964c2d70872021c08cc0f102314b1e2728194a58b1c24346472d8e5a1e8236cc6d90f254b0e29386e5010e1e44384839ea58316ec14752bf8302089284ac4b902d940be84a92bf00ba016c81752bfa12a411402c9032a12b0134027805121294af6258925ea57706cc92f5175a4e209648ba52b98096019a943d28724b94ade26e817a87eb1c7c1fa52b580be4902959c03323564a92943d2870d49) (ReplayFast.packedGroup 6 0xb40338007009602241ca85088ddb15c403a46bb80a2019a2c4c089000e019a284cee125623f021f4c07503ea1e1415982c50412042c08683e90b1245cc0b085e7083210ac1db82b3020e183c3768cbb161233bc67485a501e23c421f4c3e900ea162403a82b3058a0824215810b083204348b983b70a121aea376c57126d91aee0fa8f591efe06a48b8450983ea06fc35d43e983ea01d415982c5041210ac0858419021a0fa40df85090b1245cc1db86bb986e15bc1cb8fba8b1315bc7aa450980ea071c284810d0212088c068450980ea07d428443e987d2071c79d43e980ea137c0fa878505660b1410481970b12156c1f4466f872e455a2c4d0b70a1315c415982c5041210ac20c83b501b60d7c1ca8a3a87d3006415982c1097242548d7823b8b5a09b203ac8ab047606fc7538f93083210ac3c28421084e1d4416282bb0a12089c455823b036a070c0df83e9076e08ac016801700320acc10481f50b12339c03a839724e63e7a03ac4e51efe07d40848bb3020e2c2408084a90f021d9c3b4866f0dda1aec1a2807506c2394a673cfa9072e28ec06b85808b1316247d484a90f020e5c1b388bf8ece1bb41a0458989aa0cb40fa850f09ca3cec7bf84b909521e041cb849b0ec222f42c4864487d3011c79d423b91561e1411d833b116206cc736423b9cae07d472782b3058a08243c282bb0a1208ac742802d08560404083841902120edc73884a90f020e5c3b3876916122ecc33786ed0d760d1403ac43d015a083c044823b19ce01d417e82d308ba049434a86890dfa0fa408a48ab8a12083c3c288ab1d0a22fc72b4caba2da1ad245fc1f504721ad43b1916d0f02055c458ce71008e3992455c2c505761424113822b041e1e1401688b126ba22ac2559193253a1a8a458c2c505761424113822b0f0a0acc104842b021610640869173076e04340859173041e00b445888bf234e4884655520f847249e435c4cab9d5a0d9c65551a7821a042c8b9806b0cc2198c8a986b7047207d47568e990952482c760935b0bce3ad245fc20f1d7a3ec40fa8397186e071c7fc8373234d22c6086810b22e6014465588bf11623f32655c8b11d5d22fe0fa82390d6a1d8c3c08f9f116313c41ae48ab805a10ac2108419084e4d7490782390d720a4c03380512515142645f85091156399415982c504121e14655935d021a042494886630d6e33c4458535988a64cfa948c02d00ce013478b528b86ba10b2907c4c909e213947a08f4500a2127c1b692829163034476848ab9cca06749b581c3032e13947a24509917e14240ce936b036a06dc0cb84e51cf91426255850905660b141048785117e32ac287935d021a04240ab86a30eca1adc2948cf1072a22ac73c80c71cb522ae28482b3058a08243c288bf1956143c9ae84ab02ae1a8c3b28529072a1adc67886a5047208644558293021a04240688785005a019c028915b1dbd22ae08681091da63d94063c0d7018d142615982c504121e1445f8cab26ba1064210842b084e1d440168e9f1cae12ac0da91930d3e03349078509252a3a8a284c50f1d3e12ac01681b5232645b43ac86a505261a7c0a0801700324a2c75a84e522c622c4756832b115619142c48509093522ae26a8eaf24e622aa458cea71d3e050400b801905660b0425b8e9904d2126c12b85891162329432284d30aa23b142eb8cc4a517132c27c836d22b63aba907c2b3058a0824086810926ee30ba678c21b047132ae9ae8f4d1d0a33c475e802d036a285c0ab86a30d4a19b46555171872e30da655c2931956035c95c8eea99573af42158419195533c675e802d033a055c352829319e23a12655c3b51fca0e546554cf1833a10ac2108419084e043408492b911d132ae21584210832109c086810919562ecc04480af11d3034477648bf8f0a0acc16282090856042c0838419021a45cc1db88bf1f623af47428f0f072e07d458488e902c232ec0788ce891d330dc0d481c31ee23fe4461c4e5032d22fe20c842b021a042c8b983b70f0a00b415982c50412230c4748ead1cae12a445f8ea3032e13242728eb503864a2a45fc1a9117d23a6086810903ea23a41cb8cab19e203449ba4cf19956108415d819709de18b4678855319cd23a60fa8e7111d23d740cb84f109ca3e7c7d4805106da127c0e1929091d308640d48c2e918704340859173005a06740b088c303ea23a473891711eba1a9e10c84d7009e08e4353817aa2e30674086810b22e6071c7bf8fa9099645c49448774a2e30db48ad8f9e91d307d4083839709521e046558b0919761d9c10c86ed06820d140788efb1cbe071c1b98f0691870674086810b22e600b47568e57095222fc75181c726b23ad245fc10d0212086426b804f02f61ab414980d111574ae474a478585660b14104842b02160aec20c810d1186483c0a4815122e645c401583b7066a22ac45f81f50f0a3af47568eaf1d46089c10c8e5706ce23a245fc335083210ac1db82c5020e0aec75c90091f5a3f2445f82271eda08644758087102122fe26a803b033a071c7408ff506ce014494248ab85660b14104920f021a042c0a4802b083210ac8b983b711860aec45f935f1d7240247d683930f7e3f849b788ab01ae08aa9b7c21b01ae3b9a9afc2b3058a082420c842b021a042c9079173076e0524015815111860aec3c2822726dd))) (q (q (ReplayFast.packedGroup 6 0x1fc9484f118a123c42670c50919c23c460288f1099c300bc034496d8856042c0838419021a3ad473e8fdd1f8a00bc1b5832d00a24a1467081f11e8a45cc1d88fa916be25b403f8f0724024a468a9864701d60cfa670ceb51cfa3f747e2928500a20dac017842b0216041c20c810d25223d140a4917307623ea45af8ce112de00ac0b38f071aee03c403491a9067d4a46942805106d600bc0868109036a49bc035928f1ff21984237866b02ae3b8c9b980d104463da2942c05106d600bc085810d02120e4c7d491731e8a06d40f8806b251e198c23786b7233a0ef43678ee28a13456c28450058ad64012941c5ab0b31497e03a91578aea3a4283dc5691d793f4603591ad0cc93dde02792230cc914268b5834f018e065c162810b0566043475a8e7d1fba3da401781a9009e3f447fc8f771f5245cc1018f45039a07c450b80db0a124a3c23793729eef013c0d4802f07260dc403586610cbe454c066834108de1d1c0bd8f771dc53f4602781a9005e042c08682190cca1aac35686b7052608e403581f106e23d148b98fa8818f031c0cb92831cfa3ad483d8ff9058a042c15982bb021a455c1158ee30436497c942917304063d140f88fd1185d4a160cb92831cfa031c162907b0576455c115925f1d6a3b8c7fc8f071f524a14945d15b1ed14a161958073009600bc0a186650d52191c06e8f26a4bf06740d492691ed1031e0cb928320f60b1415d8fc524be031a8b8c1bf1f15031e0cb92831cfa41ec7fc8eb5021a04248b88fa906ce339c0638ee2a2e345c403a52838aee01d293ccea31ee23d846738ed2a4e700bc01a8eaca4bf4d9c115522189aa4672908c0cf02f541ee2b68074a03300cc0178e9e9f770d9c8918fc48d4b03343a38ee2832f01d40cb856d0d4922f689188b106e60db480c48b19cea0d9473846a5832e22c43528e7906d2448c73a46a5821a042c4588cab22e6065c0e1837506da3acc83d835f1f824a9495886a51dc20a4c95c41979162042c08688bd032e45cc655ccab06e60dd47d24cab9cf20dbc7384197917a22c42798cab1cae3a147328e7903e206dc95283690d4639d435b8239041e086473484f103a6065a655c1c306ea3acc83d835f254a1a9414980671e4922f645880751f7622f41b9836d195645c47564caba2d232ac8b88fb0a34f09746184caba2ae070c8b88f3f19563b6a8b8c4bd074a0d1a655c1f1254a32ac6785169838610ac2108419084e10b47e684a5254a132c8b6875909ed22f645e80749f7722c403a88bd021a042c8b9807506e615e47dd5157858a0aec086810901a245a41ae5095a44e478c76d5019a2463e7a7e8d15b03993dde10793689e23013479048b19162070c9504ec1806a4a12729ce9f1d5e33a6028929a916301d445888bd8af23a42458cce911623a1426588bd1ce2395c73c91e90356456c7344ce991623a1445e8e5700ea39d46738e5b19d215e415981070576042406b8cef864e04f2674ce751d0a39c472b842b083239e41d88393077637e2673c073078e467a458c8b100e922f672b8075021604348b98e65036e4a6474288b18ad63a42455c8ab09d6139c7bb48aba03213bc7b8478580a20d5a3a8c517235d1b467e98fd70bba3f4235dc167040519b625e83a506950fa6085810d24210d16244854680eb01d474080750f0a0d147d6802d07d23fd40e183730cda1b447e486bb2012489c1ae875709e2033494a8f6c8d774da411186bb1ed91b461b981c3021a042402884cf00d60a4c06893730eba3db49138223201119b603a8785068a3eb40168eb907d23fd41b981c309463b9c94b865f052603343ae91d51eda13e4267915b1f910fa67d6851107d20d9c8b58fc88a2306fc7c743e99f5a3c2c1f4866122a6482c2f3900c868b00b4023935d1e923a0478581b5068a0fa67958067809a019a1a2c1b50cc245b49558f8e82af01cc044407585660b14104807502ae395c0fa842b08320d141da8e79072a28ec06d8ce1256239d41b48e7d07c715bc748434582ae0acc16282090f0a01d47278e5703ea00b42158101020e106408483d107d20cec19584a9072e0edc45e8b0917664d9c6768e5b08a610dc23280730e7e0224334866d22461bac73a83451156190c1f187010a220f0436843e98f0a01d40ab8e57005a22c40a08751224639d419688ab26ce396c03983e89157016c7304769836e15c473e475189564aec73643e99cbe1a7c32180dd1cc1055e03a815707d2448c75743e982ae01d43c2802d0ece3ad43a883e906d64d8a1f4c02d0ece3ad4028806b0cc2454c8b687691d3e12ac1f44769805a042c08691731d5a3a6490585e71d811d460df8ea687d34d748c98e9e83ef0144086810901a2088c75181a909ba4dca0abc0750f0a00b41f4875100a207dc3b38ee326d2083c1118f69035213740bd93730d520d9c8b68fa902ae011c7a2476780a2127c0e1836d099e4a0a0fbc051005a07dc3b38fa9008e3d140da815724f21a923b3c3670cdd07de24f81c306da133c0fb4751805a448c0fa8fc503861d4433086b50472083c9b492b91dbd1d4624f842b0216108420c8427021a454c8b68157085a45cc7cf839706e60d02376d29f252d1aee02784d126e514261ba92b11f890fa603a8785005a0fa425581b524be1a9414986ed0d7606d4255925f0d4a0a4c351866d03ea) (ReplayFast.packedGroup 6 0xaec20c84270456289450c80b71dc23bb49ba83bb00c63b7a08fc2b3058a0824063806300c201242b6811f26ea00bc907466b9ca63ad21f1c36b24dd047e06380491d46044c75e41119eda3cac7e48f8f1fc213741b587828073031c0248013058a0acc72b80391cb6017c088811f04123a040fa83e31cd20b1415d8e85044e0864335819d0225047e8ab8110822708643a686648223031c01c8e5b00c239d402f8e6909ba398472b801f1cfa06ac08882191d0a044c73c83690e7647a47468e7109ce047c28b873d1d1212849308757019a1cdc736411f818e00e472d8e7d022639e402f8e690356395c21582c5056610641048e81076a07d41ca81d1186d044e06380391cb6395c088820f023d044672d805f1cfa074402f8e69035601240308e7509ba05ec35586b702263a040098110823f042406b801a8223047c11c4039818e00e473a8063057602b416282251cd2085c0888e611cd20aec1608e6d0516069c13d8c408d4342bc079466ba49e4dac6174111818e00e473a80631cd2085c15d80ad058a089472b82b3022219ac1048e8103ea28c406d857b1d2119ae08880c7007239d40318e69042e0aec05682c5044a15a42bb8e851cf2036c1df8a52822707d411c4111818e00e473a806303a100e605680c702121a847308113030e00e473c80db077a282c53c80fb155d00e6089811104363a141968e5700e6031c00982c505660b0401c866b098a19b48f582090b1309b40b94039818e398472b80491cca397c01c81f10282067406e86430d3e4aac73641138222086c7428e57058a0acc0848113040639940f885890ed21b3e5c880b71871162672b8e6503e20acc1628203015a39e406d83bd1479044e088821b1d0a031c730832d1cae01cc0568049022639f42678e5f01ba00dc2c48e7901b60ef41b487dd0de51626088821b1d0a0d3c72b86f10b11044e0638013058a0acc92785690411044608982c5015a0aec088822b018e1a840c186cf0de3395c0638013058a0acc160866d23d608247408e5f1d1207d49228e6504e21da48d346cf9cae044416280ad057608ac089866b869e1626738856d0ae23a0473e88b10cdd047e0f385888227031c3508111031a39841968e5700e602b402481091cf2036c1de8a0b0fba29e405d80f50ce6191c01b8e5e822302b40888e7901b619aa088c3d1018e39841968e5700e6393c0248e5f01ba00dc08886470ce602ec1e38e850ae63a42088c101020e04240a28147101a23cc42681110226114c232811f0d73172c39f46a1869e02b403280c68cd70ef4529458983e24c8473245098e96293a19fceb503e23d120aac1551d59001e1c9800683ef10ac2108419084e3abc0f8842c832f18bc3054157877a3b420aac1f11e7d0346267836923d1031e06381970a1225b406880750aea3fc2068c1550cd603440cb80c70a1225b403a858907a60cfc35083931d5e055c0fb46a19f3e0eec2b48fb083ef07dc757466b8216043480c917324e516260aa85090b123abc1b580c700ea065c4b6866b09aa41ea335c05124c916260cb80c70a1225b40688393067e05547cf836b00ea15a462c433f818e03440cb850912da01d41c584b3068d001e1b1803b07b648e438b80070cd60222068c0d102ab14240cb80c724be25b2068c075032e031c284896d0856042c2108419084e0434068836b06e23abc7cf9173085a06d40f88155067e11ce2b48fcc867f04340848cf1047247c476f4155805e1ad435c866b05261622068c0c700ea065c284896d021604340688eaf00a205540da8e9f22e649cc756856923de07de1dd8ebc82ab0144085810d02aa3a7c8b992731d5a01ac330866322a61c641a08efd08de3af48ce8157877a07dc74a415580a201d4019806b0cc61c6477e907a81a311cc0ab81b505660b140a88203186a0acc1628151040606d401780c70a12041c51c8b0719c6036c0688f0301e201bc350815481a306d4017810d02120144937928f00d611bc330916d02aa03449b980f11df63c3c0c0924082af031c0cb850912da01d421584210832109c0ab842d067e06fc79d433fa4de4a120abc473005e031c03a81970a1225b4215810b083204348b983b1067e1b3c0ce81c71ec2013c03586610cbe19ac06681570cca23a2367cc77037e3e0a19fc02f00a21bc4028842b018e1064086810b22e60ec4239802f032e14244b68075067e06fc035926f0cc2198c33586b702ae1b3c474c1c711d11b3e21580c708320ec4086810914461b3c06d433f805e338419f48e98ad210ac162842105761064213810d0212089c4744c59a4ce3ec219fc051021a042c8b9802f1efe0cfc0d48f5918b2480277ec3bb07b531668a9866b0682055c2378ed706aa42dc1dd8f92867f043408591731efe0524083806b186e2bcc44986610056454c0b3833f1dfa03c462c4ce180a206740e38f5923ee13749b98ed688e7031c03a81970a1225b467086630e3211cc2b48f9307b60eec7c1447399c2197c066866103e200bc0638075032e14244b681bf1e224a449378473250b15a47a64473a4de0cb48a9802f0856042c08384210832109c0869173076215a47d8834108de11cc8ce83bd1dda3c3c9b98f71038e4a12948d15303e210ac0858107083204347a0917307623e7c2b4832b06823f3423986651ec2071c781928595e6)) (q (ReplayFast.packedGroup 6 0x31c0098065097e05bc0f382bb00c20b14031822502f20d4c9ba8a19023e036a1d2c3a522dd0d4e0638061034b01942b680db0de505e60328179034a05e40ce80391cfa05640db8e64834b070c8b841798bc615d40bc819d02b200e40d284e5144506960bc819d02b2031c01c82bb05820a3c61b82c50576017c0ca856904550566021815882f3455c0da85751ea9002e00580fe82b312fc0ff816e80df0ea48df406580de004c0bc8fad06a6019477380611f923a041b68e5680cb3cac0bc8fad00de004c0328fe102b23a04019802f1e923ae4262874e82b306940ce81591eda05e47d6806f0092004c0328fe11d020fa475c8073042e0ed21f4d2810e9e13140e641a5834a3a021daccef24f5069605681591eda05e47d6806f002601947f082c505660aec11281a9042e286406c8209248a4d74617415986a605e47d6806f0092004c0328fe105660b040318fc91d020db47fa9281096e47ac75c834b1e16403401781591f1e09b41ee81a504b6286a0acc1c702b23d221a9c1791f5a01bc00980651fc20b14159810907d23a041da805f00c63b9c7e48f2b0a2203641048eb9005e4a5c03986610cbe465423d818306a62f1c5d8823302762fca23dcc35248a4d721a9c32d0092061c0c183530c8e11ec90d88e686a703d407b8d1d016e0d4a288c06f076a018c7e4832d1e56017c7738e8107d205e47d6804900ca3f840848efb1d7200bc94b8073140e1f4c5108661030e191c07a8a74876b3a040bc8fad00de01947f085111dce035c0308efb1e563ae401783b48a233cac7b68e8107d201bc02480651fc2144406c8eb9042e00bc94b807319de197a288ce8107d205e47d6806f009201947f081091df63ae4017929700e6197c3a58cee87d3144474041a5833a0b141598209036a493c7a441799d02144403781a51d0200d402f8ee700c63f240bc804900ca3f84035865f232a478c80483e9099e4d821f4c06f034a018c7e4805f1dce05e47408035009201ac32f919523c64024149875d00ca3f842b891c91fe906960bc806f1d0200d40d28f2b076b3db47408fc90352012490c8f8e834b3db474081a9006a05e4037804900ca3f8416282bb00c23b9c1128f2b042e01ac527865f01b233bc0398eb882f33a041b380351f9201bc79580210026394c7b680611dce01247c780758352085c13d92b9235a05e2037c07500ca3f8406c806f1fea01947f08efb1f5a128c7278fc9224640240d2802d00863a047a48373037a0ed41a0838b1d110ed60328fe11df63eb48a98759244d06960378ff500ca3f847278fc92246402426583351df63eb4251810b020e04341f480a11ca600ac1ae81e71eda05247738f4900aa087c02081a507693bee02283a7237d393e0378ff500ca3f8474483a71f5a0d940328fe11d120e9c7d6838b00de3fd474084a3038600d472783409d130b141598107021a028c00a80430409393e01a80510dd101be03a80651fc201bc8b58fc901b244f477383c70ae24022088c36706a901be0328fe11d0245ac7e480c725023eb41b380d9152901960378ee71d02012c0328f49006606d4744806b0cc23e3c8b69271201a04447e483bd233a136480885dd202504460328f491d0206d40378ee71d12044475c82c51c9e011419982bb1ca63db411281c9042e3112744c1111d72393c02283751caf3fd425b834c9ca7042c086814b00c600aa727c0651e923eb42588e8106e2393c78592871f1d393e0328f4903723e3a678c4b100821e668d59192876b48448c9406f80ca044475c83d1058a0acc10280d30856041c20c810d002a028402283ae80cb044475c810b021a052402183b51eda1e64032917300563eb419a8fc900ba13746788e81006a06a49b940659c9e0ed403780651dcd01be74083b51eda393c7e484dd00921e640888eb9021206a4037865f019a05ec107801b81a6006a032c0ad00c9393e0308cf18f320ed47958ee71eda0b1415d82c1044a3e3c145821704f634723ccc3b51eda044475c804319e20124740836b06ea0dc47e48ff51f5a3cac03091eb1dce3c2c0188e4f033a019c3cc8f8e9c9f12e415982c104da05c2678c1111d72010c0a4810b021a45cc678802a876b0ed47404cf1866a3eb41b18fc8876b0ed4085810d06d60dc47e48fad00c645ca1dac3b500be018c7738cf125263b9c7408fc91f5a00d493190090ade404a678ce811fea070c7e48ff5099e3a041de919d00623c2a3a6c1c500dd0ed60888eb900860524085810d00560cd47e483b51dce0ef44b943b582223ae4086804307a21064215810b22e60ebc06991be822301f41da8ee70e9a3a041da8ee707a201f403a804f02ea0184088474d9eda017c06343b59d0202b41e8842b083201f41da82c50566041c67880c70412036c031874d1f9133c67b681a900fa33c41e8842b08320ed41ba83711fea3eb425b834b002601d2678c07300963db4795802f252e197c10b8cef828619c4066817b02f202e423c80f50c85338e10b8a508e9b0ef43a64ce188be049227ac4f5227e463262ccfe50cca3d9261cc44305c2180a61bc575144706a47bd496da22e0c92474c737101b0efc1de8fcc8fbb018c93447698886180a3a6c9ef147a021c55047378856108420c84271dc23bb41dd8ede8de715ac15981070576042467746f1821227ec21582c50842) (ReplayFast.packedGroup 6 0x135419f411fa356047a257cf9f1e063d047c184b1250d11ee06991bc885b198432f916d232a0d5423784d523263d32215c01306ae031a213c3bb2441108605c856900c90fa6027817500d6197c06691950cca31648fb8fcc878b004c06380450aee0e961d2836706e23f021d2cf9f06d63e9208fc4b124b9040605c80cf802645aa05cc17900ca02e408090c1023e0db41ba8373195607347cf80cf002600b445e8fb11eee456c7ae40cf866a05e40328107021a394c03780a91eba03540f381ff09a23b6c79f87470066033c39a411f820202e403290c102f23ea41b88fdd023e0364037411f86ce3f1401a80131f763fe47bb928a820302e40bc83a5078a3ea401a84211ed2109c7e2810109ba013c035811f0d4a197a080c3a508423da402780b900ca0fa40808f44884f0e942108f69009e02e41e28fa9006a05e40328107021a109c009806107d23b8c0358f450cc2197c0ff9153019a02a4858838b0ce9109e19a83a50172042c08684271e8a0524021802a884f02e41d2842688430e9405c83c51f5210ac19a8e53008610847a2442b878a3ea401a817900ca041c0868fc500a2109c7a281ff008602a4050838b075201ac7ee866122a60d04069846f1dc60ef48ce4427878a3ea4210cf07096205e49438f8a87d30f147d484b1006a05e4083810d00d633c433081e722a64a3405443c5a18201921e0c04f0ef90e960bc928902f213f21abc0d3021246f21a9c4a309a213e21a1c1e7015107361d483ad1f49055e215810708421064213810d085a055c7cf41a5820e043476d8ed102af0eb40a0c1ff0151047e0278013005a4dca080c1d102b102e60bc8065018e004c024811f0172017c080814102ae3a8c7b08f71005e49bc0358f6505261d7433683e882af05e406380b900be0404032811f0282055c0d2802f00623a620d2c0c7009205e4035865f019a1b0c10c80c70092134479787831f25055e06380491d6a3da47fc802f1fa105060638013034a050423d8fc482830db40ab410180ca145c06380b900be047c02480130ad605040e68fd7020202fc28880c70172017c0bc81d11441073606380b900be047c00f802102f201940838537093612fc29c81a5039a19ac5788c35010e31da0a0c0650ada05e427381411f8a3abc7b08f211f823f4c017837523a647720a0c17900ca0504017834308f63da4793873b20010d0e1b692a282833ad474d8ea31d8a0db439d410180ca15ac06380b900be047c0248fd7020200bc75a8e9b1d460db426787831d4d04060638049023e02e402f80650ad63f5c009810108f63da479384dd0f063e2a080c48b00ca15ac28b80c7009205e421082bb06da133c03582930eba159c27c86290942164481040b9823e031c024817900ca02e40808fc51dbe3abc0398157252e197c33881410176086c1a18fcc828305041a1c0650ad63f5a0fbc74b1442060c527415786ea055c7e041419d5e3b7c032880d1f8205040abc373074a3e7a0a0c1790dd9040603280b9023e031c024801302f205041b684cf02ae0404017806b233a197c14991950eba0d0c0fb87371dd619b484a41f780923b3c39c8ef1099e019425f802102f2152428b81f7235e0d4c9304343818e01941de83c703ee3c942b68f2e83ef012400f873903ee0d0c0ba88ab099e05e40328fa51fca3fac28b873d242a3f9a1a1c01300ca19b42b68fb083ef133c0bc91c88203133c1b680650202394474a81f70cc2197c8a9919506aa0d5c1e083c5077a3acc336927306863ab20fbc74d1d4d055e1b680c7009205e40328157005e3a54751875521723af42b68eb282af031c1b6804902f2019421584210832109c035865f019a055c76986651dda15ac77a415786da031c024817900d6197c06684cf02f20db48ce83bd00ca475493c856d1ec905562518340828301947718eb5018e004c23d8ce7200a3fe205cc11f018e01240bc8065058a0aec08491b12032069403586610cbe45b48ca8157065a05541078225031a060c05c8f451d6a3b8c7938141251e07c4039864708de2e4407b835681730cb4063804902f24064035865f0ce24654267835703ee3b4474f8f1700e602e407b80fb110e190a0fbc17919d1055e7e281f70e6a3d020aac0c702aa01240bc901900ca047c0d2806b0cbe465425784cf233a055c67483b482af05e4032856d19d2055c1af44af818e07340c5804902f24064032811f034a01ac32f91950cc245b400f8f451d6a3b8c79392bd251e339c39c8fa9095e3fe480092171ff906960638013034a14461b6847b88f60dac7ee41a59f8a3abc1ba8fc10ada45a20aad1b1023e031c009817900ca04240aa81a508f607dc76f86cf185d11ee1b683670cda3ea20d2c179023e40640d2842b0842031c0248419084e01ac32f9195188a11ec1da842c88f746c40638049021219ac95981f10d9e3b8a1daced123c63d3219fc3c7233905560638179067e019208fc0c702f201940318061023e07340aa833f81b61bcc3784155818e018c08f81cd0576018416282250092004c0bc80650ada19b40aa8f691e6e3a8c19f8f5c82ab031c02481551ff23d3475e8fb1067f0dcc9594155a03246c406380490cca1ab4149806b076a087c617815506e60cfa08fc0c700c6074408f43e99ed23dc49138f5c876b3b8c1b98eda86a712842c88eee823f)))) (q (q (q (ReplayFast.packedGroup 6 0x7660a281d88da70cbc3694385865e0e1235fc32f0d7d199616e8664895f117c2574473860a11ca1a1c2ef0685069617081a480bb017495b46d188924c62367c43b26091b0e01f920a8d5b0b7c98d405b80b61ce2355c3c709aa086c86140b9897e02e2352c04724891a8622493348ceb011c8e3466b863a15940c291388ccb11049624663a2de4304101459188be1e2488a87970a230494258c21b264512be1858618895b446497386e288f706048e1447388ae4b2a237c5cf0baa14da216c45f222a1e5c091827f0c3110ae2288466884f109c24d85f7048e4482213c1850abe44e2210c44d0f190fa62b08635014d0f168c48122876b01cc01b86a0875b119c1d4d1810c310e9618a92be86b3118418f862886af0dec21c840e86970c5c14543438b661822160c2bf055e056c10242bb844e08ac03c92e483ef0bac969826a839b0bac0ad92d325d10696221811682fb0ae4156853f041105e62a2860c82af0c742b0862682a317449034141863e118405386290aba481a08fc15b04dd033e18f91f28173010c0ff8172815312ec3a84075809e1b0a037c4ef03310196852817a807309ec0be401b803602a401c80d30036019405c80a900ea39f40a08e791cc20cd416282bb0582396c2b48e8504560efc10d916b06b2018c746829500de39a203ac01b015200e403290c100ea036465540a980ea006c01c8065218202e40548e7d023e32aa054c039019e02a203ac01b007202e403281511cfa01d40678e5b0072047c73c8335058a0aec7298e69044a085c2b48e85077e34e20a8c01b00ca00e48608e7101720cd40bc81511ca6055c73480d32342396a0a8c01302a21d6491391231d09055e00d80390152019208fc2b3020e0aec084811e8173006c03282b3020e0aec08480390172047e06c911b027902e600d80b900ca00e486088b11ce2128c73a84cf02f239e493087590eae465408f8151a2da010c72f8e65007a39b208fc01b007201940a8804906aa0ef408f415182a20ef41ab8e5a82a3042c086897112e600aa05cc0b9003639f20a0c0d90071047e05480d31cb5040606980a0817301942ba801b1d2102a6083810d014200b629f80a28037019405c802d003602a42bb92fd074902a690280b880eb01841ab406f8506348200dc065017215dc00d802d017205e4032810900de01d408f81f71e8200cc2108fcd01523e7c0808049009611ec76f40a9829605e4032810b020e043419983ad005602a4024805f03ce01ac76f866304364a7208fc01b00ea01bc016806502f2041c0868f61009e047c0a881ff02ae02a401a8f83071601ac330865f22a603341a08071095a1b4208fc07500363d840278065017205e47a0803300d6197c0668140820300cc035866122a6041c0868cf1020249d203ac06f023e0d5c19a802d1ca601d4027804b1da501d619a802d1ca60434085811f0056052403780b900ca48340bc856900e9047e03780b900ca483419a802d1ca605e4083810d009201842b4937500ea07fc054838b023e00d403586610cbe454c066834108de15d40bd8f7a823f3c747ae8fb11efe135c3c14075823e01d47d28c59006a474a08fc107021a3d347d8803319e201ac0f386610152454c93b4075820e043403a81e701520e2c08f86650d561ab438c829307b601ac1df80351db5047e79b8f5d00661ba493a407582263cdc6788f5c80df01bc0bc802d0036031c08f804900ca02e4757802f00d6197c066807500be3d840a0c66508e501d616282bb1dbe036c2b48fcd11d208ac914406f82f200b400d80c7023e01bc024802100ca02e425982c50576394c030834b044a036c939806b0cc205047518e9b1d2a01d4753414185820aec145810902823d7478c8ed306560e4c03987d714124abc53b4141839a050478e81a51d9d07367bf8ed7034b0e4c671414185760b0413d807505163b6c1c98a76823f01240108fc11d66394c030802f1eca3c9477080751f0d01be1c580c7004200b403280b9058a0aec0378e5300c2089406d8a4f0ad24dd2037c0c70092006c05c817900ca3abc017806b0cbe198c06687190ad201247e6866507b63d8402f88e8803702e4037801b005e01942ba8ec680df019405c802d003601bc01980350006047c1af8f3f075a46fc06981a5077a467c942411f80ca02e4016801b006a05e4083810d03fe07dc05480a1075a07347ae90b901a63b6a037c033006a041c086866d24e63cfc1d4814080370144016817900ca041c086811f0842006c33683a900de035405481e703fe01ac32f9195076a33c476d91e31f61006e210811f00a20d3c01680b902f2019400d81f7068601ac32f9195076a0f1439b88e923c63f921e2c05102f201ac330915300ca041c086919d085a13540f380a907160eb493a8fb08687042402f847a83ef071c0ac401b858a0aec0848227003607dc1a7919d0e6e23a41f48f64867f00848db41f789aa13747b8411f80a205e4035865f019a031c05c80650ad20cfc08f805f18b2109c0668f711e5e137492d8f92823f0d3c063810901b6047c0fb873715290cfe03285770171047e1a7927926ea4ada080c38b068500b600980c70086011401680b902f201940808421078a10ac257805109620cfc288806d023e197c8ca83b48a233ec49318eda867f00b4787833f1d9912c67c98ed7067f) (ReplayFast.packedGroup 6 0x42c436f828682bf057c0e542638a1a0742011c2d904c6446a00ec023003a032a8cfc2e5064d463628e8206a31314f48108608a23b0c3c172911ca30b092c146518383020c54793518183020c5489c4ffd85fe3ff21f3c3e70b3145ce2f085e50b3145c63d1861aa2d744543cb8ebca2d3115c22d8e30a2cf0a5c6e0515ba23644dc36747a385c21e8a8abc15d03a51e8e3cd87a314474254511426381e2098a88fc7890d0e0b6488f82550dc51af629d860684c3098435e46f186660cdc80886f08a8311142a0422f8b76152411745418a8245162d8860689c7138c24d513f862a060489f869b0f4212bc99185bb0a924caa89fcce1015a11ee23d83a4a27b089c23dc2bf08f53c9631a8f24a12b0b8484a46c1849211ea0f4c6870d16172c36081e88f3b0c142e3879d08e5194607480ed0ca144ee2cd85eaa24b0634112512384920b2a890d1150f2e3b4c15f8ebca23b076c857879b0d2a3af2289c51d0765076628981d8a2370b6421e80f10229445e22180f12275430e34490b98dba42c617c8324a15f0b842218689223242ba75ec30b1d7922c618188b0a15f069489a8602a14f1a2408a508984ba4222852c047249142563449119223e096c371428981f6116414492f3024541ee83d8d67053a369283dc299053635c2821c30f064d098e8a28262a0430824102804324b140668539019036e06d482850198366429a809c04304d130de3188ec68ac7158c61b5011804e0064050500d860a10b4343500988be0c2c0915005861610b2670c30b19c11b661ce86d9262d40062a480ad04513e3e2808f8e9ffb3b6c30d409b888e026a7fcc14d0296089a30cd1130c313fd6991830b08be4b6a7f8c22b044e017c8de4feb84d23f140b74fe7830a08a27f2c2430b6a16b44064fe18bf247e27eec22123853dc63cb8f710be20c0c08291150f2e338414080ad0b9607541154fd784863b8a140c30508be12bc14081229e9b3d3434342718bee09c20cbc2ef0b66065a7e9c5b30c5e1a827e8c44705da4d024c4c989131a00aa7e6cfc5255a09a2769c7971da53f2618c931c9f8b09a4261826c9f831c14390839b081a0fba7ddc3ef081a0e627d8c4450a76183a7d6d11d0dc53cae1898f2a9f5314342c34fa58aba189a296c5590a593e4e29e874e9f1f13bc2f54f8ba2520c927c3c3e1078b11641e2471188b61c4278ec2eb02ce3c727c1c30f1eff18fc1934f7b8c7e14f42bf4f77834e410a7b8c5492645192e170911e83b307643254f6d9eca04f27b4d12719d13d9617585d89daf0c2c22f8ed726453d8683b81b7207d3d761b290629e4f0c2c7934f598c820c9a7aac24305153d3622d92ee9d730b842218eb8805b00b41014f498f121e5c2394f459cde070473f4f41857e082279fcf9b200e07147494f3b88b20c2c23980fb1dad3cbe866904b037242b2757c2e11d5d3c9e0ed8225227202b42a48f2719c13cae31c83269e4f444c9914efb863a3bea792c5d306b13c8618d91208eab14e43aa4f1d8132080a785c43f072a180a230c2431d4e42fc2fb8f0a8337118418f819a9dc33b846e04f1985aa180278bc5b31e2318ec3504f0f848611ea785c243217e0c542fc880c8a5b14b41c34f078b76152430e4f0382b6081a778c63b1de13bf62e9828e9df715942b18d1c9deb18bc2e991cd0c153bc629e83429ddf16d40b1826e9dd714fc1034141814e15640a04ee7825630a2771c1810695183629d860c9dc3327c0bb8d609dbf116c96b4edb94461e8a76bd11302453b4e96084ae8847104c21183b69da314342bf4ecf829e3942766c1db063a15840ab8ce909de44e2763c561014d3b160c791389d3f0bfc74f4ebda646459c6704eb98c0644dc0d24eb580fa14749294eb388224bfa757d1190d120bac22184ad034a180c15f92d89d5b17e40ef82ca9d4f0bac0b485b504d53a8e2a485809d3f1e243ca8e9b885a288a2ecc09f0bb108ee123823a9d3305a42da826e9d2b18d48e543cb86a20f2a3c1c50d0f053a4618381249d1b042c12291209d0b110c1708e85022939960628e649d0b44dc3714e81815a033a73ec167238139e68de84110235026e17686e9023609a404d93269ce30fb48ef419b8336017c0674e6d857e0ac41628cf09cd30afc158826a9ccb030c0154e61857e0ac41364e5f8876181272dc2470b31233646688d10935395e12385ad2309394e21f844316dd3946122802a9c9f24ec14d889a9a4316d42f54d1d85d64484898824709351766223811a8baf17642eb4ce9844e33a41154cf1a26248c41654cef8086493a674c05f0331338e19f849b004e032a138c2470595048607d81208417082c13846a38eca1a8a655c2cb2262077c24d4c5982d2081a61bc5650935175e2eb849a985f49341034af183be0e1a511c65b064925c617e812491d30bc404f820891cf15842bf48bd82b60b0413448b181f622ae22c8122910f058c0e9480d89361f5c0c7828c84170afc10547d78b9e175424d47d3848648fa3c1c15b03a51d5617581690e9f076c102455b8ab6157c24d474b86064b523a3c36324711cf62f891828e770b549aa439f85ba0e7a39cc36923c91cde26792608e6b0dbc8f446f3889a4492088c05102211bc622293488ddb117c96e46e985da09b20dec1bd19d11b5619886d487cb0cc41f2464d828e1932120c1470481)) (q (ReplayFast.packedGroup 6 0x1b61c58546805f06741b684fd005e0db4023c75d05261d32017c4db00da17e42fb84c5066646bc023836d099e01440ce8f9509fa1d5c8ca835507763e2493f866d1d5600bc7c8406d86da133c028819d00da3b047c04f01806a475a036c06d06da1a16028868480db0db4028819d242a1be4333806d00623c0290ad2151f6a0db478f805b0bbe3eda90ac36d099e06749449214a5cb0d9436152e1871612fc0ff8546a44b13e49129052a5bb17e416382bd0bea13a495882250acd1a9e8be84e91ff6079c35352db86e23f0c96cc57b1fb5476e2bd8e9289c717e42fb833509c5421e8ed91b89e67004c1ad475f809e1d7a24ec373210d00e602783350bf217dc2fa814922fa126c24e92d925b6176c01c8f32a5b717dc2fa92daa5b317dc2fa92d925b7176c80152d98bee17d41b985db1f6d140e1b683731f45136e0e8850309b54b5e7ed8f799f7e0d9c74944db82920b0c15e828b03a212e42f185f90bee45f424d83350bce17a47bc92d725b23f6c96d83671e3e3e047da83fd09b54b6e7378e6304fa0ff449b52d99d1e3f541b38fb6a5af39ac7b183671ebd3de616182bd051617d4495897712fa171c7cc8f7904f63cca96ac5f90bea13a42b352d38bf217dc0a4917d09363eac26186c31ffd45fe2f09006a2fb17e42fb81490666131424d4353a2fa3d6c1a98f80a2fb0cd42fc85f7029245f424d84c909d247248bf8fb2a597402c9138faea2fb12fc26192cb09a245f47ba52cb8eea485480752c58ad63efa95fcfc71f560d9c73f51b38c82410a864c363072212a41aa8001068105ee1df817a80cb134403250b388560e8c8584efb8bea3bea797c6e10f331c2c3c6474583e606d43cc4685806a07149b2447784f60a7c3638477019a1d1223bc6c90d8e1ddc066847683433cbc0d681a1207d05ee10d81a709ae05ec342922e911322244468297110542a60ce806ca0a7013c0d4806a917f13748d94781872e00ec45f878088ef16a423b925aa0930cf41f84edb9db64c1a81ed0a9207a414c0d09048a15342cc0dc81ad215142ce85981a321910ea622883a8a293110c23191490dc5144e3a086892232069461c807d0a25183e2d9860ea57b10dc21889f0a57714ec3188606a5730ba431f860ca56f0c7431345318a620e1a959c0b70d314abe36785a5261945a616c8114a18f0c241d64edf85a6431a2a1c2f30a85048618181209ca711448b443e7886a394a162c3091dbd093612683e685670b1400d851d0566082215dcff905751c4e1858712a45b10c491651ef86c647ba285c5050a154ab618a9346a5570c1468d4f8b85a63e2a2c8c2fb0b214a3e228928f08cd4a9616f8600a5470b7408b52a1848609b4156828ea5034c5c58250c785ba4a02106c14b04193e2e7c581169eef3ddc86381a920993dde0df8f76a53f1144229844d184d44de89b9316a53b1a240d2807d05d6082415f84aca22312b40d282bf2221465e17e9196a537346c69b8f3b1a611a4e3498468a53313c424d529786161cf2827d04d06ca413a94ac1c3037e45ce86b836721b50d261239172808b01141a4529385ba0452307c2ef0c1d4a4697087a087530ea4234528fa5de1cfa946c451260d411e0cf81b5208d48e60a492389cfb0bac1028e7d04114a2e3de82310f814a1e17f873c96cb10d421b8b64a50b0afc1218ce8a5030b8466e40a38146059c96990129e8b3d140df81c31f1949ee1698116a473053410249fba47227ea93cc435086226da93bc4bf0a8d49d695483b2a4e7147400d526f886610c4551526986164d62933c1f306bd49968b78347098209ba931c4b5097209aa907d20f150d49865238a5d04662a4a5b5c437086610c45b54045808e011292fc4330862260a1d6c4510759497622283aea4930bb4767826ca48b111c1d75229829248a2920cbf5247f2ebc3328ad4868b12041a24b71886a10dc2198b70a47327f411b8a04a46310d42198aa899570bac6554b81886a10dc2188b80a453052c0e452218d12199225ec4bd068d486e16982d105aa2c4a90cc0fb04151a4e34981228417114c99e8122808b0bac022820aa42f482c5024f5580be3d52908c72923e5483e5288233147547ae4588a72943f285c50f4e51886a10cc6eb4c33a26239441654a1f949a47ac50f8c32a41b27fc502823513f5482e4fe823313fd481e22982fd0ecf11a43498124805f00bc3b34b9397260a6c5e1520192da04928fdc30726b147e6430884b262e21da50fc231143d387e21a84330862387a8fbd1f7172608cc5c851f7846a08dc5d44a1988a60bf499f4a17942e28c411b8a18a3e711341ff51f199520b7c69a4a17846608d450b51eb846228da75ec797222a076c18a8ebca3d3446c8c6d1fb116107a617f82fd185505b608180f103d2446a0b5c6a502da05ac1d9476985c21a2488c81a50ed201f48c651e5a266180a8eac18d0521468e0c091a3074941ee83d8c6918b60a5c6385167a2ce36622a1c5430b6218228e9c1610391471e11f828986060a2208cc2d9087a04628e0c103020a2b828dfc0fb0f39176617885d88047166c0115121862a44828dec2e9236f0c347bf51b1847e008a8d6c2d50c0546ae10882848b2b13b42ca51a786060c2c6e151a183ae0b5c35848e98a7e23a236fc4bf03a512462458490845f02b4117417985e605e2143c23f05f2) (ReplayFast.packedGroup 6 0x478c7af8fb312e646ba0a1c76d0d563ecc2b78fbe81a300fc0e08f8080bb015c1de91d8807f016c01f8031005e01747d792c501a23e9a02ec05b007e13ac018802f0bf217dc2f985f5029214740e38fab099e127c27c8757112231fc63b8527186a160414a805d235e3edc0a18f5e852b00c401785f3098605a427b8fb482874654066832d0286474445f85c10b8e1914651851f1919071e01f805b006200bc0a484b91f4e17e42fb88910936137c068cfb3077631e201fc05b09d600c401780d10a0600fc02d84fa807f0344254851d038e00fc02d8031052a133c27c91df0eb20fb48a98587243e17947f4429581a2016c2758031005e140c7ef40d1838e016c01880d11fc6139c7ef84cf23be0fb47f485e51fe503460e3805b09d600c401780d10bfa0a542f683ed18f50a560178393190a0fb480782950ad23ffa2fec4cf0e6a071c06884cf006239c42f640d18bca179c80380d1202a00bc0ac8eca8bdb00bc80781591d85140e1c88c7689f717a47f944e78aea3fca201c1590aea3b2a14ad0170776320a0e3c1c70bca3c520e3c031005e0ad42f982c31e2609b427b411183863a0a02dc1c700b60f44018802f0be617d408882950bc23e640e28e8e852b31fc6408c7d086a1144231873f0f2e4c1c3208c6c82230a5479f81c702221284267859b006213ec3ac91530a05071e02d82951d81044608882951ffe016c2ef900282230444251849f038d044602d80310bda17f43ac87570eba454c8ca829309ce3e5c72a8fb503823a2c267803523fa12743c2811106820f8422a837b0872100a273c05b0bfd01768ca80cd0bf217dc2fa88911902126c27784e71ebe3ecc8da855300b917fe2f285df204917f626780310bfa13e402d85ff0bbe3e622ffc1c50bbe3a3a2fec031217a3e5a27bcc7f18f6169462b405b80b60a5401784f71f1a16ec15e82c31e520a3c1fe827f18cd13de14a8f4480b717f414a8f4509b200c48e48757232a016c78d8031005e17d4640803109ee1a1474944f789b200c48e48757232a016c2ff861307a20cb42bc8685006247243ac84a3005e17b42f985f51c9a3a0c27b85e51d1517fe79a85731e6117f67c08fbf052a3eac26c80310af23ebc3ba8757232a016c78f44f78a1e162c9018145028e228c44a889d0c2a13da2bdcee91f5e015c25191e68a07408c7df92e51e2913de2fe85ff0d72118a262c1ad23710a568ed84c509ee00bc25c8571006217e416385f7057a05242bd85031122126c2728227052a3df2281c57b0a06139432fc1a91ef9140e25c80310bf217dc0a487d5093513de2b8857b2039131606b80d90ae20af4163822b0062131475f8e9704360f1c69c44c5805e15c415e82c70456476c0188429056a107c20b84250aee08249278013118613147768fb30cde402a262cce71daa06a414ac219188900c614a84c522de00c427b857b1ef113de27b836b06ce3e9a27bce7b06c639ca018c4c522de00c414a8e7725b63e8a262c29500624aa426284eb805e10a420b83b102b20eba262c57b25ad0a5614a80310cbd0a5601892a90507140c73b83651ce505fe8cd8e7b06da3f0a018c03102fe138c1418fab09c6052426285671ed600bc35281a90d4d0a0e0bf8375052a070c954828289b74774798428385060d768f08f5e8507134402784f70eae033481d8275008e3c7c1418fb6852b05fc24f92a91f4e071e7d785791f7d00c6018817f838e0dcc0a4817f0ace39ac2fb85f9066a126c274841f082e10a416485951d1e00bc15e82c31cc60a54141821f9d0e39ac16382bd044e06ac26d417f838e0dcc26184bf0902128c19582bd05860d7492a804900c6398c7358e831d16397426892dd1d0e143c10f817f1d1e0a2c023417f8286162c141847f0d5e05fa0e3c4e3038e39fa271c1490972138a26dc2191881071e7c682bd05863ca48f08f6b051609ec02390031e6606b42f9802f18d61d4c1278c6524b216947ff40478bee17d427685da805f136c8f08047005e136c0e38e771f8e0dcc9548fa2869f15cc7ed4047808e00bc26d834f038e3f1c275819d09fa1d7414987399e461276026849c808f13ac1a7819d008e067426d81c7069e13ac2788335006a3ca4026806b0cc2454c9698f08808f011c78d804d1e0213f2275d2a9069e136c0e3819d09d51be601a921e8acf17e42fb8335253113ae7c08fab008f011c27e434f805e136c8f08e7683ff018c1b0406d8ae63a4a017c34f09b6071c0178e7f099e39bc37c8e7300da39ec0ff86f70eba1dd474185791d2507fe0178e63069e00bc02d8e8f0bc23a4a036c4db038e00bc73f84a3069e133c0ce87370e6a1d643ab8e5922a646540ff8e8709d6432403684bf1d0513ae27585f90bea0ef42b382231cb901b626785f90be6476486480011d0601b40aa41ff89b6071c0178e7f0946067439b8757232a1d648a984cf0e6a39641a785f90be60eec39c90c900023a0c970815480db07fc03646f9869e136c0e3802f1cfe06748be84ef1d1e13f43ab919500b6398a1a7c4db038e00bc73f836500634aa4739402f869e136c0e3802f0062197e95492be8063136c0e3802f00a2197c37c8667215200c4784465f805e136c0e3865f22fa13bc3a6465f89b6071c01780511f5600d4854865f232a3ca402d8ec1a2fe400a3a6d00300b63ca2336c573200d))) (q (q (ReplayFast.packedGroup 6 0x138c01786f922a61d640e18352805f3eac7b5803509520e440288340800f000c27180010062001c7d78ff7006a128c0178f6f03621344912402f800e05242fb85f900060cd401f900b09d2126c261900f00023ebc01a8031005e42dc02e8ee9009601ac33091530d863c3201fc0070006138c01f400780ae000c2718335000200e41e884eb006200bc2fb814902b212fc00393090ace13a403283931d6e3afc75284a3078101960a48003097e159c271800100623eac0328f5f009e1dba02bc00300720f44275802f058e0af40a480571f5e019425f85490ace01741138f5f0432311a02bc00309c60cd4000803907a213ac01885f7029200d402b8ff7097e001c9848567099213a47b58ffb043201a202bc001006a000c01c80310946464437791530cce1d6402e805723ea034202bc05d00ae000202ec00309c60cd4000803907a213ac2fb8149038606a47fb8f6b000e13c49844003800200e41e884eb000600c40178fa300ba3f1c06a8fcb02b23ac41c9806c81ab000c7d1805d1f8e00e41e8800109d600c4017839100db070c63b405d8002000c7d18035007200c40368fcb09520e441a086eb0eca01740f3921301aa3f3a02ec0031f4600e40368fcb0722000401a803109520d0437380cd097200bc2fc85f70292493c00c849b09c213947ea8f63098a3e12000c00300ba000206ac56f1fb501b600184e30aea3f6a000c0031cee00e40178149000239fc7418e7302b212fc0688e590ace132c0368e6a81a30cd401c802f0bf217dc0a48159097e159c24d84c909d23afc7b9806d83561cd2032c3350bf217dc0a48faf1f6612fc274849a800301b428e803907a200c473f8e871ce6127c068921d0eb2454c90f800101aa39ac0d58065041e4b5206ac4e903fd034673f84cd1d1e17842c34075872a07d4909406d8a3a00fe2a4803907a2160201cc003007200fc73f805d89c639da01fc039007e000c02e8fc700064b6202ec4e3007201747d58035006247847c68ffb1ed6135c10c878680bb00e4271866d007d00e603a803f007201b4743403980ea00fc01c8003069e3f3a01dc1b1009e019201cc075007e00ec24f805d09e600c401782bd05863e540e280d123c20a2c7988f7318c209fc01c40d189e213b47b9875f203501d601f80d1099600ec24f803101aa39cc0e184f90eae03341ae821900e9035601f803b0062127c3c084f31e8a489c3ae829301aa396424e8e9c81ab00c42798f45244e1d5c3b5803f01a2132c01d850f005e0b1c15e80d5022215540a185568223083c10c87dd1cd5035601892270eba0a4c3ad86b70eb2454c01f80d10076152401785f30bea00d40aa80d50221050e2a4855323c2089c6224111945a28bc2938a250aa608e206ac2c7057a0354829806b0456012c3ee8ed481a3000c0188fa301a2489c3ae82930e7239da068c00303823e1201dc00300763f2c2bc8fda80a346a4829403b806200bc2fc85f702920cd427180511f563fdc0ac84bf1d6e159c24d803b1ed613242748ffb043239fc034c1a9009e49aa028c3350bf217dc0a4805109d2126c25f8573202901768f092dc80a30524028805b0ace12fc088405b83560a5202bc49d1e590146018814900a24b2c25f856706a501463ab80cd066a17e421482c9083e105c0a48051201612fc2b385951ee6136c80d40518eae03348f080510af23dbc10c80751d0501467be821900ea3a4a01fc0031f86138c7ef8f89038200fc7f48fa7006213f43ac91530d863c1201fc0031f86138c7ef83351f4e17e421485f70592107c20b81490986159c2ca849b09923fb47b384a31f1206bc8438e7a800f17e42f992768007000c02d803f1f1206fc73d400381a200fc018802f000e01442b4856f00ae0e440018ef7216e197c74940578ade4052028c0d1005e01441c8839300ae3fdc0ac8eb680af001c0688051072600bc02b81590ad63b2a02bc00701a201440e384cf072200fc0188355077a15ea028c00700b613ac018802f00a2015c0ac8eb70286071c74b4057800e034401f8031005e01747fb8069000712a402b83bd07b647bc38b871500061d8c8a991950ce2432405d8475046214a202ec007007e00c40e38355077a017437a871907b50d560e18e5c838f00fc01790b7038e0a560e18e6a838f06ac01f405181a2001c01f8031005e01440e380699dca42dc7b581a71f19014602b83bd0e8d001e0688031005e001c028900b02b23afc0348ffb038f133c25184f480d315d480e4051800e034401884a907223a1c028803506821bbc333806882870ef46fc400780b613ac0688143038e03441dd802f02b2016c27585f90be612fc2a381e7000e00fc14a839303823aaa14ac3bb00b613ac0188df8800f001c75b41c780b613ac068858102870eec01885f90bee052425c814312e6126a0a1c3bb09ca00c416382bd1bf20e441c981431ede089c10c8d38828700bc20140d181a23eac0a18faf0aea3efa0a1c05b1f4e050c7d983bb02863ecc26a8031038e1dc437b835500a239ca0a1c143005e42dc7af803f034e3e020e3c0d11f5612e402d84eb006200bc0a48df9038e132426f84e51f663d7c28791fe838f17e42fb85f309360cfc4d0851f1f7e15bc7d984d50aae083c10c88c31ebd050e0688fab0972016c7d380311dba0ef40e381430de9071e2fc85f7236a) (ReplayFast.packedGroup 6 0x14ec1ee925c899711d48b99050813f0cdc199853f013d0d4e4e783530fdd132619b8333088e0f7404ac09507610d4e09b8352898710f44d844b984861262255c63f0a7a4c92254c5610455127617a811a878b0b8c9804353800620e20aac7ef06a60cd41998137026220e443989bf12f226c41f080f112360f140aa893b01f6425c8188367213105561218155093316cc177826c878b25741e281548853090c18c8efc878b0bf42d982ef04de09b4121893b1c9e03ec458815b078a1a5446885c70d12274c3328429032d11d6827836d06e64352214c4451319105e894811488070f5437243db905a26c44ba8983118e0f64332914d08090f06411896f010e22ea1ddc2ff07590ede40d884508e620ca1cac1390f610e46430918f11d50e0e3db87e3231e1f0a1aec2e306ab0c4c193435382761fba04fc447013e0eda1a7c74122321b3a1a0d0b1064a0bfc4a143298006208214ac3d512990a4e095885c84331a441ab4207866e0ccc99941ff932a4c5c46d41c79042000c4b241ab8ee605ee33b80ba82ab000c4e7410192960cf44a94075924a2114078916880db0b8c7954055890a006406a8f2b05c605ca028c45306061a4a025c877231e23ea001c06d033a00fc08783350006012c1b8805106c60dbc83790650ade15d483490670952015481c804103e6464c351921280ab12a4287833506e20dbc1b190651cee39d40ce802100324934822933909ae015481580750ec2033492d903280eb0cd400c802700ea484c81481e70201015602a817a8097000c025803f066a0ccc0a1907102aa0d9c2f4907282ab012c19a85e921f9050e1b98f5c80070ccc025800321ea0cd4872803f20b20db42f490f2800700fc19a83330286000c873805d86ea415a001c3350666050c878804b007e110c2b790570aea43ac001807d034a1a243a081550fde0f5c02e41558096050c199833521e2415c2ba856f21d6000c069815480070ccc19a90e91f3e3e8c010801920fe0ecc1ca81f50006230461790ce82ab050c19a833321e215bc875804b0886036c842807d077e05520a1c03f06660dac830803f06d20dac199905b007e012c1b58443066615bc2ba905f0776050c03e8155834a1a243a0899f00bb01742334143866641741d99027072a25fa036c04b007e01b419a833302864164839906306ca05520a1c33502860d8c1b7906f0bd241920a1c3350666418482b83690bd2416a036c04b007e0cd419981ab00da1d04202837106d60dd487885e921cd01b6170844306661a2488c806d034a30e403e851d0766224c3ed8131027621844a58453028606be370870b08cd06ae02582e10666226c3f78131027621cc4ae81430dba1a2488c81a518721474036807d07662632036c03f066a0ccc02b806d21ea43941b681558bd241c20a1c1bf26e101ae12182eb2605012e025806b1361044e89b866480d7012c03587e681ab0b94795406b87ba036402583d10042031c1708443026204ec035844f08d21cfc3a08749222a1a2488c865b0c961b8c06a825b10ce4dc44a940d5a23230e428e8689034a192c17085fb0bde0354429929d23f1035634481030652463c0898125016a0352089c30b06060bf44b589291296241c47285f5217e199445c40d5824603741da80d1828a051c358406b85c2110c19487a910c62534229920705fa11a439f87410e924454344865b08d6192c0d2832500a6037484a83b480970f448ad804b080a1d0434491191872147406880d507ba25fc486866500d503563f180d187a2012c20287410d12192c88c86e307d616742d080eb0e7e1e5c8ad8443020617bc227870106f60e041c180d101aa1f2488c8c390a3a1b8c2cd8689034a01f4087848506520064088813d24a60fa4137816f1fae044c29487a51172236c45a8761260e1714322411383ea0692088c2e3236503561e884050e82446461c851d0d1206943258037088604c409d81f500fa0ca404486690222494c42987a701aa241a088c32910961e9445c80d58c8602d450c40d188860f4402584050e821a2432591190dc60fac39f85ef0206113c380837b01a223ac1ee87c281a3110c1e8804b080a1d04344864b22321b8c1f5873f0bde040c227870106f61e5c88a8499092612342428495231e0b1406883dd19c61edc06787f881a30f7c09888608097012c8ad83d10926123424280290042006424a8333004e1fbc48d80d9018e0f744c4899f06f6034428e8527119a3c0c103889b000200e47bb40d188864bdc61c404b87a200fc19e804b0e8210143f783dd131901b63449119034a0e5c61c406ba53a2312032c06508cd01a617f832480cb113c02ec44d1335015e170868922323c2c0d2405187260e4475c404b8d12446432583ed0dc500fe4bb803f12de012c22181030bde25e423387410d1244640d28c39071e1bf41f08974807f00fc025c979089e25ca01fc03f08860ccc4bc851308cd00fe4bc83d1080a452439f87410b3644543449119034a30e44ba915b121225dc01f885f116224ac121826d05d607d445d403f82621f5201dc4ab0e8900e60a5849b067e00649254031a2de025c352402f85c244ac61c40079d1e09f410f4003809e06a40894001a552000c8f080070006138c0008039006200bc24f803f1ebe013c01d877d041e4b547d9403f8072001c01880010006)) (q (ReplayFast.packedGroup 6 0x15b411680290a921fd43fc84350e7a0bfc1858292836f06dc1a98573073d06de0148339012a15240db883f086a1cf417f830b104204cc40043afa0c2165483741b7867210dc001873d041a0c2c09984ea8083128c02081b72281025619b833307a20d4c04a83af248a0ecc2f692510b82184a30ac0ad1fe9184e41383d7104517062f6807d085e00a42a481310b8117b63fa80030f61025604a85ed0a7e14741e883530052152430984c90ff21fd430a879b223210d430182df0f7d18562a493230f6d184e422883f1016200421a82df025f479499140958bda14fc28e83d106a600a40978095108a20fc40584510bff10d416f85fd8ca6180a097c3d106a6147429f85ed0f6204bc2ff87f5086a17f430145ff8bda1ec409780290f121e5c3fc854908a2186c17f87d08bfb0b5416f88b88bdb0f441a985ed000600a42a489db086e4a3c3fa82ff026a25922f6c43707a20d4c01485490006276c43b830b251d170608784eb06724c8c001879b11aa1a249514095866e0ccc04a459586ca41da2c4c07d01b515ee00082048aab0c3c8cf44a9866a0ccc87a90fd06ca441a23bc2ef261d0a0e14192be88eb4d0c33243c185ba07d408b433993b6000c422420d92ca4a1c4ed41e588a2114c43d41ad80020b1c15a82048197139c39e830b0f6d0256223809481934d0c88d40ab81f63e1a052c811000623ea04fc437086220b204dc335066607948388365007f0db482c4029809600fc01487ea807f012c1f480ca8053012c3ea804b007e0c8c09e87e30c6a012c052803f004e008406485f5091a121419a849506660f5c1a8820d0672027c01491cb035a055c3139163056e40bc1e085e70b72093c04d819d08ee12a4055847521b512a619a8333219e41141b990d088ef0cd419990ef20da0dcc88043c18bd6143450b41ad891a121401080190bc6177c31081ad22c6066425481d3057e0ac42c441ad866a0ccc0d690ed2116427486790d50e56439a0d6c335078243fc84790db213e434483283ed04b606b423b43c1866a0ccc23a8373206640b4822872b20d5079619a833321ca050c87d40298bea0ce431a804b014a123401085610052458c30f81e4841b0cd41ef90fc83cb1584083804b0c6a00fc2fa8493090a12540138339013e188c0f283910bd616e4176820d05950e4619b83330ae215a4922420d8bd609940e78a16814b0bd405240298c6a121401480210032125401383190ba60a44214828f041a0abc28685eb0b72029627080a4809704dc02584c309ce0cd41998391104e208c419882d104a113c1eb835107c20dec19e84651f423e7491a4391826e012c26184e70c6a00fc16983c1072225fc4cd899707b20cf422683e108ca1d0434487210cca0fbc462859b09a90e4609b804b098600fc16983c109ce113c1eb84650e7e1d043448391130e26ac332911b11963bc448943918e1a040c261863506a20e444c1837b0cca0f24463854909aa14f42f3857e87230d44394911507c20ffc2dd835902ae0e44289c33506660dec19e8fa10e010f06273897712e625d44b7844d07aa11943a08689022e446c1e08ef11211012e09b86351702144c4e289a1136e25ec226835107c20f5c232873f222a1ca41ff85bb06b2055c0254513826e18d428983dd066a0154001882310660f5c1a890fc8a2704dc31a8335066601540018823106620b44128351067a43c2281c46509fb1c243a140a58c1a029227dc1db09f30c7425444f787460c921cfc4c302f21bc2194c3d508d10a561bd923680ab209c00189a0807f015409d89470c6a0e7c02a8295007e0ca41ee84f9066a0ccc4a684f71296254c4ab885d06f60cf41f08351020a3e8491686fd0b761c3c3138549079113e6189831f06320c744a6894b128e255c42e892911ca0dec05b874a8653015409d832889d713ac4004329865221741cfc13100a90ca61cf89650652015227ad11511610ca609b8328873f015427b84f5129a18c426182ef129613e420891550a3a14f409b88b9073e208227bc43508662594261894a89eb00fc02a84f5098613dc4a544f9929a113c01f932911ca19748c744f7929a0cd4199895312ae251c1a8833d21c913d64a6803f12ca241c22784630e8244643678952819f0c4c25482b11e55032e01080270196033a278c53b045913b62b09336870710d42198990852b113c229886280ab00fc3e880550fea05ce1748f2a80ab18e43f580550f761f5421a87e3089e0d440b98133208619741c141738fce17ec24283350032125417282e302e61efc3e485b902a6169485d40558a1a01540e9403f852a00fc3e892b9072b1fd400183948673041c2238338807f0a5426184c9027620844a6896507ae00fa275c00310ed0a5614a84eb02761f6a275c29507aa04ec3f14295852a252a273c43708662092271c5b30c7a1a82270c53d0da1137e29d86d089b718ec26ac2f30a7a1822266c2f325c5130e1ee8353888a081a0aac3530052008400c80270c76055448d87ef1e2e0bbc77888390c1a23444d8843d1312199439384cc82ab0d4c31d815505ea1b44306853d026e0bd4052c4490032009c052811a82ab13544d889bf07c2166c0aa88390986135e88d872707e513564d883530c761a8441c82d902aa130c08a868b0e461fbc266c35302aa0cdc1998979137e0f841f8833d131a) (q (ReplayFast.packedGroup 6 0x3f6c74980011eae17e42fb84ef067e141c0de9006809301248128065008f011c7ed40659efa137402490251f3600047ab8e93037200cc2ef902324e21a7c066925b1e6901267cd80011eae3a4c0dc80331efa012491180708097000c104820500f24582020c003062a076c12190bf1d1a0434159901300563d548924035857e0ac41344029800612fc3a8400382aa00a40014021858a444c8c7400380061cfc10340198862119a001c01902aa01043cb928d222a008423582ff0136079409281050c36000c2f8897707f625d42189237078625ca010c09b10be000e04d81c7040e1d04344800310ce04dc27588010986446c19b8ef110a5000e0e3813702aa071c00c804105fe026c0f282070e7e445409280ad004200d404f8797012a1d243a0868907b6086c001804b224207741698065022d012e47888eb009623b2001c20702aa010439f8797000500860e3804102aa081c39f8797026e130c001c0032242008204fc09f02a9081e0aa809b03ca119c202842f24be49e41e88206806b071c0aa809b03ca00d439f8467013f04dc04f4035838e041400c804105fe05542f8809b03ca00d419a8333222a1e5c3948125012a02b419c820d08620d4c16283c3078e0d04380915f03b60f8415692df126e261c216833d21a90d4e4cd8f3b12590d0647688f1259a237a19cc01900820bfc04d815503ca44540928797251a11ac04a81050be209d475e821b067223b447783fb078610c4380433991e23af449b41c782aa071c1eb87e2838f026c3db8155080a1cfc3f1801900820bfc88a809b02aa079409281050f2e02542f883c30fce1fac2189330808305544dd8431072a1d043a486890cb61fe40e381370081071e3fc81370671026e09581310f6204c43f387eb025604c404d8155013e006417f83ad08561cfc3cb84730e821a242dd911b0f9a1f4c3e441358482172a080d14d0841026e04d815480cb006417f82d300fa040c2f88035091a083488d80650b66126411e82b7057e1b5c10a81eb020211cc45a8f6911bd040626d88ca8083027c00c884500820b4c17785b304da09bc121894306820a6c453815b1f620d4a001c339026a027c233873f0f2e0edc00189c508e624fa032c91308e6240a025c3e1066a0ccc19e83511f3a144a00cc3f7026e00640aa89530862012c09a895712d60fdc19a83330262071c032885d098618ec39f830b020244541d6812307fa43c2025c3f70096055223ac7230e0d0fde00c87d0838f00640e34395826a119a193c43708560e8c01341dd803200d441388211046202c1eb84050e7e1e5c1db8237266e201a0b8c553251d02968a6842a8147286402ac21b251d008602a80210671009e169806880430b14052401982760e5401082e5006a121400c802702723dec29e92b90c7e028c09d817081470b9409d80a3064d05c6286817103b90ec60498202864f491c19343838c7a0d0a1b4c435254900860aa8139004210d421b84e7257220fa010c13b027204cc01083d102aa1ec43db800308a61fd43d887bf0de211d43ed41bb838a06ec81f420d937626ac2398932836f45ac8a54021827605540148333004204e480881350766147495c81b6826b114409a41b78f7e17fc3fa402182aa06dc01a8369041a143424984850a8e0064246802102de0d7c8de81990276411c3dd43698c82160a1a9c845132a199446d433790c22004332884a841b00d424984850b0a160431f854683ff000493341f7858e15ea02ec36900b9032e0008202812b4c8c30d845710d501d685181a9206d00d60aa8549006a02540fb81ff01961f6c03a87d0819707dc04a80350a92032a0ffc1f7012a00d42a4813b026e04c42739287252e2172080c101128d07de01a81b7836e25fc1ec8972836f0f541eb896e813700a43fc4095812a00a44be8035132a0f6419a8333013615bc87a90fd06ce41ca04ac029066e025409ac44f134902560148035066e04d44b580950ae615b40db857107a215241a987410e921a2488c865b03fe0bac0fb82fd05f60be443d88ff128604240ed857b217d07de4b5848d00420e0c083822d041a0b5430083250b3607dc000815b114e4a9c1cfc1c10723069c869438386860ce20ffc99503fe236c4ed8665045a21121a9c3d108d10cde22885f1026a00d42b9856d036e0f442a492870e7a11a44a582a70e7e1d043cb870d0c2e25341bd83c90dfa0fdc4ab4135812a00d42b9856d036e0f44014854905420cdc39e830b060a215c09a87cc866f0d4c19b887a86a70b8c1888326866f0a844a1805101f62722150c2e32475032e099813b0272032a0dbc383045a139a04ac56d0ae215cc1e880350052152404a84050e7e1d043cb8689223206dc11684e7066e010439e82a1060a04541a980f112a646f44994353920e46f44814337904246f41db41b7890a12542dc85eb0b7606dc149c4510c2d06de4ed89250d9e26ea04ac573006a00a42428495066602540db89db132a24944be85b913760cf42d290f8836f00d404a838307a205662a49286812b15b42b983d1006a152411684e7250e00a41998995108a24944dd80f1211a0cf44be407588664a1a020c075137500d604a838b066a0cdc19981b70722111c1499245076215ac87a90fd220e12a426784a300820d7c0ac819d228200d48394293836e132404a81390ae6) (ReplayFast.packedGroup 6 0x53c172923924e60b2a016c2e5002e05340a48025005a48e2213c14b029e4432212c2970ed242e220fc2fd05fe21e214cc299053a249a20cc45308be117471c4417852e471a20ac52b082a18ac208841d22aa0ac428d4415855a0ae48aa84150a3502660de917a811b0a5c8d84029862a076c115810705e20b2c124824b0052023404c802a82bb05740e4440d8ac218b21fbc18122ed0f8e2f2826c87b708ac0c58224878f0b8c7ac43b794160f5450442c38586000413443b584563fe40f841f7848601042fb800103ee02a413543a792da048a1cac5ef08761bf21bac39b081a0fc215dc2bb0d0d0d7e0f1853086a717442b292b6868310e419e83a0867f113400c4339886e10aa19bc4510862194c367402983b600a219ac1db22be00a6112912f0052080a0d5c1ab0aad0cce1698417004d0af627e8398857744548c7428da566463a141c43d01e2135a0fec1f903fa0b2a13ec60b08221064314913102a109ee2448243091612040aa406180c20d6a12ec0e304ee090433f80fe84b3192c1da81a48007000c924421f800632aa10bc0031d9d08360018c32840f000c7f241ff8006158a0f8c0031cc907960018efa83bb000c68e41cf800633c20e5c0031cd905060018140838f000c23041bd8006175a0dcc0030575064e001842682a3000c0a84191800611ba0c5c0030ea102a600180a882ff000c984415580062032086c0030ab5033600187d6812b000c9a9408b80064d3202dc0030a6d013e001934a8093000c0454047800646ea01ec003235d00ee00186488067000c24d402b800600aa003c0070bc200ea003c04f008e00cc01e8049021a134402d800102fe4ac400383751f120d7c7f684a5210d001e00084f303960b0c15e828d000e39ba024c001007a00cc279803b008e013c0e582c7057a012406b8e6b06e60db47af818b1ec5012601d8001007a00cc2798047009e072c16182bd051a0b1c06b8191012a0334737804906da05547c2419181ae000401e803309e6072c01d8047058e0af4747837306da3edc7ea818b8092055695882270c82287a04ac4d1000213cc0e5805b04fa179404a8573210e087a086cf6706ea39aa066cf8106e639ba027c033007a016c279803b00020b1c15a82bd0be617d416185e10bca0a3413581cb044a1904086804f1db2085c6288c4f189a30fc6208c43086a0b6c859404f80020b0c15a826b019a013c629410d858e0af4112800105860ad413585f30bea3d6c79c8f751daa096462a8c5d18be30fc62d82ff043610d494740cd800209f47a9901f1de6096410b8c3e80c710d422885fc808f00cc279803d0002073c02d803b056a0b0c1348c570bca013a01ec03309e600040e98f4500c6011c20f82bd0bea0b0c066805f025200f2032cca5197a02dc5d54063808e00ec01991e109e6000415a82c31e8a074c14180490bca09ac320804f187e31541198c30809b0f8421d92ae808f000c08691e10bf217dc02391af007600cc2798f450bca13cc00082c7056a15ac2b98205098e05fc0268c34808f043400082b50066478427982c7057a08ac7a2804701ae034c0bf8203186a018c0324047806613cc01d91e11e8a04340aa8f4500020b0c15a85e504d60b1c1ef8579040a288414183a7008e013c618415582fe2882086c03309e600040e940cda4660a3c0c9409f852e42c204dccbf166a021c6c04033806617a401d4071800201c473781b31ccd01c600081b5037e3cf2027c001009e3cf47a8825b1df1013e3c5825904ba3bfa019c03b00023d1c7c681b3056a0b0c73f81d3006617941358fff04b249c462b869f019a013c03891e1050501c60008f47009230c40f981f10135013e73f80011e8e3e340d98f6b009e01c48018f6b00023d1c0198f8d03723ca413d85dd22ea3ffa04dceb721823fda04ac001094a12847a8407988863e2a032c00100c90136000804d218215ac031806586be3d1c7338f431d423d3c0e183e280c707c475b8e59037a3ac2026c001009a018c0328f4b1fee06f47e5406580c600040f98f471e860dd40e1849f25121cda031c0011cce07cc741404d83fe3f8a023c001009a011c7a5404d83e607c475d404980020b1c15a8203218207da023c1f51d4100f65cc8c81188a008463c403b9d2600ec0249007007a011c00081bd1ead00f60008f570092401c749803d23c206f47ed403d809240948038f9b00023d5c7498f7d098a1aa48b6803d1e29012602485e320490126001803b00923e6c0008f571d2606e401985f9058610942f3902324e21a7c06684c51efa052c272850b033100ee7498079200e018c0a580651fb6159c0008f571f3600cc0dc827522ea408c2608fbf06e612ec80a8f35009a00ea03cc0651fb6012415e82c324120a3a032c00300c6052c7cd80011eae17e416385f7056a0b0c032900709ca126c25a84b70966498c8118f79202a081412c81f3197101960008f57037a3a4a031c2bd05860a2a024c2bd0586012414580491f3600047ab8e93037200cc2fc85f7083e0af42fa805f030e018c0c8818d02523f6c19f8065200e0db42678c81188a2e64010919c80cb3e6c0008f571d2606e415a82c3096a12dc93190231ef2096462b40499f3600047ab8e93037217e42fb804900c63f6c79a8065204a09fc1fe8c671b56062c7bc836d067e12dc803406580c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e424e81fb08861da43cd8741098a12942618c8c898b131422d84511921131664a844f1941130e2528c9506523282252c3152582185a24ecc7319162bec6518c930882045c17f8f4c892f0c542fb915f0bf2076c112803d0a7206b219ac315055e092412580490669125618a81db044a06342f982f3092a01240859122892b0bcc2f9831503b60acc8bc833483ef0bac0fb4287886210dc57b8137144d07f61678286800300040fe436f82123c820a1c36f0285123e14c8888882b18c420a440d863a10320e5c2b90395122e2998af082db0b740b641938eaa064a0aac31502a90a1e14b8286890f0bb47e64207862a081a213c1050e25011625e8044884b0adc94242c789661b7a0e5c2c70395050631a8140883f092c2cc428ba2421b6a135c2f504af18c43064211a2422ba2100c435145a10d421b813715f507660ed88e8836713dc2334059812e3baa016c4c9005a13240a68149036648e488782f305e201640a4923905e220741798961029a443c0ec915b129d06ce0d984c904020844156814d0292080c03e851d0a7a095c3e08235084d095e0a68149076209ac75c88f9046a095a108c51d029a052429e828b076209ac10888f91d7201f410182eb00b1084629e8149029a0ec411a821104af48a444f421185f614f413582d3020614740a581490bde30e401787890f261964252864b03b2094412b85cb04220854856856b21550a2e00d848f090e052c0a68497029e052400382cb043e0bc40ec826b0fe2109414587ca84031324100853d00fa14744b08eb9103a024c3e74201899205340a4820305e60bc44b0881d0ed2110c3a0853f12921f3c4ac894507b211a4229813110b106ce26481b3083e1f3c0608859029605340a482010916080a100c149029a0ec440e84950a3a01f41008eb91f26258224ac0c110b2052c91c848b855a3c9c09f8966883f1324016c13b027200b20d9c4c9029605240d984d10182125424e813f083e48a444f88470986229426287a3091512560a4814d07621252268c1b3084d10961698424884f48a43dc41b3829605340a481b3093a04fc3f887f705aa0bfc26887b30636089c3ef854908b6186c3cd876902561eb20d9c14d02920ec40d982cd05a648e429e826a836705240a683b1018206cc3fe849d027e21d420f88790ed221bc3cd86dd08a24c1c07485bb084e21520d9c149029a0ec409f84d1029206cc4209371093a1b743b489d687630bc41d841b38296052414d81a703660a744a08f391e6e42fc49044d182960524267849f055a069c0d99239203215d485644c98296005c45b922910fa08d43de88a9018204fc42488d70992133c24f8315053622ca24fc49f26e1132609b84c8899f052c0a68227044a152430a44b189623382264c2d105a62022263c23f237d067e2208f8a80eb052c0a48075033e06d4820442d885a005a250c5bb082d04fe0a5814d027d12761798f9288c30bcc29e923885cf18c429e822c85330a64482829b120108762b6822883b30164482413f863a1182076c5a30b3e11fa074c2e105360c9202cc487092e16e413584c700b226cc48e911b0d121d0421089c080b30164076885101d2240417c82d3027e0c941738f2e827f03b442880e912020a6c914888281db0b4c17e84531e5e0c949148883046e0a6c457849d120103a60a5814f069501668ad8059212a1d0421089a680b3456c169814b029e132402c9371216221941a5892e80b3456c2f782d302061b6c36e8689223211b40d28493187203b4074825500b204c43f24059a22a1eac09f886505fa114c25081250b96016410e807303de0762264c14b0292428c84490ca898f09ac4e5891722b626b2262c7690d29130e44184a510f912de2ef826e89530f8414144a585d6007a251c02f03ea3e2a24fc6db093744543cb848a84d709ac0a581492622200c2f1901884d720ec2518841093e205c16a8829087609ac2cd86010f121e5c239882e84d7128c4208829093e205c41d826b10260a5c2d290e10b8e20ba135c14f029209ac175849a894720ec414843b093e205c17c863506b21ff441792191069128622983a6893f20ec41a814b029e0d2c3fe84350296053c14591c3055a0c64407849f1082164428e91ac893f052c0a791c3101e08cc91c8808893b10d40a5814f08ce1d0488c828b235a0ab428e92388937202411b8495a452200a249c4351e3112367d6832488df0b4c237448b99c240049914485888a4aea237c453086e0c947c586db0dc201f488a870b024a11a405683d101b511862b08226862710d423340c18296053418d80c08623114430d42e7889e242a012c4490939005e0a78149002e0ab4134802483e71e5c2e582150c35009600b8311004a0c3c4278849046248a44234025802e0c3c189802511ae23f411892291149009609d81f3002e0c3409c87c70f9604ec00b82f70f7a00943f241f3802e0c3c3e040a18aa602dc98f4025847e041416b85f103ae172c343911b02761eb200fc14f029209a200bc017056a3d6200bc461003e005c09d87bc802f48a41738017004a031c0fa81f3027602820f9c14b029207cc03a81a720f1007e0a6814f059604ec00f40c181820892230c4610292052c80c814d207a15a4113813b251511860a581490392031e09d87b8803f005c00f8025020e0284063442d829a) (ReplayFast.packedGroup 6 0x4c1c2dd840f0d3a1c0436d80270a220a6467088f504fe02b449c91a324ae226414e89188a2304b4281895b09fe274417f85f102060cc419786ff081e1e8434e85108a0704ec3f642a789fe0a9c4e844ff89fe2734281817312b514ce2cd93008a07142c43882fd137a11644d784ff139a04b431785331272081c48c899d22361a1c88a8123231e140c47a4533937a142c438845904f514c6348911a8a27156420a450b82621fb227fc7ed026221c44ce84ff12b604b417084430bde040c198832f08ba1c0437e86870db61e2434a927b0c96463c03e88f51e324dc4301825b0a3a0f0448c9253119d140e4de80fb262624e227fc12d088617bc0818331065e18dc4de84ff10e2116437e8695133a22c48c78939262623d227fc9bd0c6e029c2a4899d025a110c2f7810306620cb419784550e06195c74083ce804b01f401244f788661e84385832889b71564066439986560cc421883f0854f116c4ce412d89ee0a9c1cc89c3025a04dc3f6412d89b621a409687e889f718d41ac44f186620cbc0828453246d0e6631d839909e226121ccc38b06560cc419786d11e221474285859b13520fbc3928709073226f41ea899889ef0a9c41844db88a613da153c4db054e13fc40f42a789b620dc226851304f6206427d853110860c64281883d06620cb4153846705461cfc39491f30b7649b41488815053a2014317818703120d847ec45318be20a9a289c4db0f5e04c43ff44ff82761eba27dc4db106e10c441544db826e1fb427f8137089a13ec195832f0fb210cc28984db0049144e1ea87e089f71fcc28987ed089a140c27d4513886a10fc4c5450b8a1626bc21c898a8a1710c421989808a0717bc15344ff826e137c3f6844d09f613dc3f944fb82561ed227bc105065e0cc42f784350dfa13ae3a08312854f0cc41978105246d0a8e198832f08ce0a9c39f82a505461c02273c32b06620cbc7de8fb9246d0a9e198832f03660a9c154923689bb0cc4197923689b701f4281839a89af0cc419691f3229e0cfa23ac39b08ea0fc2268d323077e3382267d2f7262d092622c82488937461c200448f8b0616ac0454461938e065c488442da4fa0e6a1d8c66511910e4616a93708533402409182fd12d109ee198832d049303ec200872f0d3a22c2103c2ef0b663bd20ffcaa907aa2aca0fac39121bd010e0ed82af049208148978043005507c618a81812279071e0e390f706ce440a0e3c37306da43c20dec603087e10ec71041a39c82392c5c6915b1b35042e0858ad0834344543cb84b08327076c0458ed12041064618a932c82ff11442298c20817714f42c14017802e02ea04cc0170131055600b827a8083005c020404b802e012a0a8c017040d053600b81fe8297005c0f84141802e05020a4c017038d04fe00b81bc821b005c0c940cd802e0542063c0170321030600b817e812b005c0aa408b802e043203ac017019901c600b809480b7005c045404f802e016a024c017009d00ee00b80488067005c01d402d802e00ca015c01700550006000816e803f14747514017805a005c09d801f027e03040a5814926d601d4038913105320c54063401f803e04fe15682b5085a052c0608149203204fc0a6856f044e031a00bc4d1002e1f3a0a7c4450d7904fe060814b02920684060814b0292068a016c02d0181031e06080c7005b08dc01640c78182238c118802c818348a409f80c709a2030209fc1f5027e22342308016827f07d43dc88470296053c19183b1027e2294016823310fe127c26783150932123a09fc02d046604fc43f43b1829a052416882d310fa0ec440141f583ea04dc3dc41f5908e135c446889f0296200c221889709a221f426d823303ea21fc8d6813f0f12126c45244db8886114c16a9345022d135e00b84d183ce00b2060c87d111a08cc3dc80c110fd038607086d4899306840d1d0cd216a068c82a44c5886a457436744c38f2e4be425742178b0a145c2c3416782ce085a24ec0dd00a6190a24bc05300e613fa24ac5cf04960a3a1f9c43d01e20fca19ac5270db1080625a84b30c0d07de06e827f01fd042e57186cf15b902ee08580490565022617f845122e100a6098831526a2076c112818d066a125c24e82b305960b94014915f0a9212541d281e7041e07dc5cb8aef09f231d476b8c7318ea31bc185845f0886223c44580f901ee0a3c2dd861d0f361e84344869b0e1606943258ce100e600dc32386430ce619a405d8089065231c20fbc31526a2076c8af8549092a0e9426181f709f6328c17e8c9f04024a3a0fbc1db09f20c549a881db044a063419a8497005212541d281f715fa0a3c2dd8af904020eea0fbc31526a2076c112915f03ee063419a8549074a131417e82751dae4c8c76987a10f461a1c36d869b110222140d2864b004e338403980dd006e0a7c02986ca898b0c549a881db044a457c0fb83a518be456c64d44c3862a4d440ed8225031a125c014915f03ee0e9456581db074a2e5418a9351092a2e948af854909f62e9c17f87a30c36115c5d044a5a14a0eca24ec31522be076c27c9351044a063419a84970092042c16582e5059a025c03e80290a9212541d2849d094a2bbc5798afd15ea0bfc21f845b0c361e84385832915f112960ed83a5062a4d4424a915f0a9208940c68497005201f404b83350092042c16582cd05ca)) (q (ReplayFast.packedGroup 6 0xb8495e84690e821d2411a87690cb628a4192815b212a29aa01cc9f303aa4af40c58a8d007211a410a87410e92295c02bc6892232196c857864b0dc6009c175825b14d500e64f98039154a4af402b9198842b0bfc4f982e10bde040c95e928708d208d410a873f0e8228a42e5868922321da40ad864b0dc6095453541fb87aa154c943403983aa14fc4f98aaf02e2295c0d680cf141e0c6c0ed818b151a4af40848a9907ae4a1c23485490e82122c2bf8227223242bc3b4850d0a02178c28386e3055e0bac0fd90a50072166c211859883ab062c5468a41019e283c13e8ac103aa2b0c61b832a83ab290495e89f305020752153d3450cc90a060c58a8d05fe290413e8ac113e6183429d82ef14d60a9c3cb861b0a9208dc2bf850d145109f6557822d93e64af4116826987ae2a62116c469032f1d04344911904d1062e0678133141d05c695e830902e1033e067818b045a0b9c84180cf031608b43198196845b2afc560822d0c6a062a116c0cf031617d408e822d020e0bc413e8a57063a076c16581db063a15840ab91391fe2165c27780c1225d09f61168139151a2abc21a80b7143108b6067818b023a04f40cbc2e506a9033e06781971582290413e8a8d031618c411685350a560a04195c23314ad0c7e1ea8aae850303340ab4197832e2afc0c5863503160a0452b8aaf04fa2a3417e8a41086a1584168823714520c7c301851d1da10c7e3c48793222a1c2c0928469015a0efc1de822926ae4412140c27d151a08cc520427d8272033e84180cf13e6290455f8453257a2afc95c81d5954a2abc332914d0651033e4f98a411582033c546819708860bf40c5823314ae15842f782dd020a09ec11b91151452049409180ad09f24cdc0ea8a7d0b9609dc25140cf9482065c560818b155e18e44f9827b222a463c52b8157019e0c0c2e98a7c819f2abc88a918f14ae049405680ce83172b0c0c58a5700422aba122c30b0be2041488a87970502172a0c5cac303160914535831f14820b5c13e8139151a08dc514913f14fa0a5c24f818500e10c7e270827c848b3c5c13e418b95862b040c58a4104fa04e454682371452091453582df227e0caa122c27d02722a3411b8a2902722a3417682df023a3c3c53e8e9f262e2a9455f8eef088e124c08d859b0dd20adc15f824701163fc20c5cac11586062c53582db04fa0914546831f065729f474f86cf156d0c7e0ed830b062a460c8b58a290db60a741924245848a2afa154c1db062a42fc7938271035a063c060418b82222a3416a827d03b60bc4083845f023a052453e8e9f03162afc514843509260a6c301859b1ffa1474374912f0a920adc7f842a78d0e446c55b427da10627cc13e828315810a661748f7e85070ba47c1427d861e0b8488e8a4104f63dc48908a7c84f7110c343878904d30f0461c4245886a0c3c22f81db03b245ac552873f06522aba0dcc1110279067e220830b033e403493d418b85e2056c3a781db1e3a449c1378269056e091412384bb1e4e062c0dc419788ba2aba096c2ad1da503f6320923a801318c426640058532001421e89a3089e09f44ec8005087a18ec1414005832e0a6413d80050b7603f4004895109ae255207ec2991262135c49a4009825a0b4c00480050b7603f414c90b1052e0a9c26b890f054626d2153c00913862444151c62f0741002614c800904fb04b42f78299086e040c26e400589f6001213dcf25000905a6343873f0f120694785846881fb1b8438586dd0d1204b414c80fd04f61084002862f014e0c7c2fa843d025a26a488d891108c216cc1a182ef088a09bc28b827d02d20ec213dc12d053210844e140fd8db604b414c843702060cc419785ef0e020026226844f133100160028869025a00140cb885b087a0a6421b847d00120cc423c832d089a1084151873f0e821ca4344840123e611b413f80fd0d061dfc2e44197800a04cc09d87b4800b04b414c843709e20a9422984670e821a2408b807d05524d6405685ef000a1fcc0cb88d30cca263c1ee80da832f04b414c843709e2114c2338741000a17bc4da82a7123e1c84198832b07de166c0cb82a304de0bac0ad930111420a6c49e4197800a04b414c843709e217bc22984670e8226d4390833106560fbc2cd82a7123e258c1e2893d04f6270a007c2f302f20d1c25e84c10c1100160968299086e13c4152845308ce1d0434481150e421cfc39485fb087a11f41988479065a065c13d91f30b7617243bd86790eee001488d89b9126218bc7ec91e1052100160968299086e11f4195800f000a0cc423880f30b4e0fba0cbc43d025a0a6421b89c7081e18bc0cb83430756139a27fc50100b510f614c8451025a10dc198832f0be2040c91b43b1825a0ec44c2441f8bd6141c20f802c8497174c7e4841b049647348e5855d0ab2016c8a2802c8497092c941440f93520a9c48843a18be6065c1a182ef0b66104c20885350a5609f406682b70b3218942ae805a8733033431442a7853204b488d80f10d161c8c1cc4283825a0cc44dc83a111b20a9c4c984450a7611dc1418606874304b419884d51de20a0e2cd828312450a9e0968299086e0cac19780870cca1a3434587090e460e841cc851d01e20d0c4914299825a0a6421e89ae85330a6428588708533140c4ad82a709fe27440968103065e0cc42f886ff0f42) (ReplayFast.packedGroup 6 0x1b2e364829e873710e41bd83d307351b0e2b081570ba233a235ec6351f91086608192c907c20862154c2eb05511ae622e86b787a60a32357c1a10d0d018603091ce879702dc1e5442786f60f4c21346ab8b8e105a354c2e51f050806318820083f3110493d406180c213a48f08228806b07e401a425981ba0962353c50700591a8e21a91ac813312042ae80988c4b2c7c1198b0884d317c418490c70dae16f42e1826888cb144c26684d50a86119420886248d432df43328cf68d3f08d45d2469999a619945a742018a261584994813f082214d4100857e8d2714342c28587042e14d403a85eb0b5602a40e846858a920642341cd0104663572312c5ab0c4a1a062ae802c8793005c1e4447d8c6a158423e8e951d9905964588cc6829b27c43328a3e807705940a640178bea0c7474681db05d613e497880bd002e00ec35d820c8b930f542e4436f977e08cc5ea40cb85d6076c065836e8cf7166c24946799e2e296a134c64d04d119de0fd8a668ce70604131466f8e7e1d043cb911908e628d498b8a808cdb171c1d6466b88e62b4a334c44d089e38d2333c27b05aa3a7c12281ed1871198e0a482c98592010227dc44f09f5197e17c82fd17d5197631e84768cb34cbc50d465382c2074a328c55f1fcd17b63728bf081270c5408382f103b6024c89785ed074203040458ec48c9f2c0c98b8b4a8c93027c56941ad835a2d720b4c2e1086605a2323c687223519161ec83d51529190e1ec83d51c090ca6227914d065118fe2278451183502e605c85808a7314e462c463783a645bc0e34633889e0ca2316c50d003d07ee21981fa800312fc000432988660ca2232c62f08c9125e18a84968baf0b3c2eb41939de2064a20ac62f0829092e318824a8c57076c1d243f7862a0fda0aac31502a91236169848c874f0bf41d340e985f203a21dac31b0769010617580408c530bec17f82fd17a9189e21a82d50365148e21b82d30365007e16a801e8a3f147c6e783d71b89147e1ec83d51b8d06b63328cde810b1b8c2c581a518720214040851f0a4606b205dc63b0175188e33d80108c43113c2298bf68b930c1c2e4461f96524c5c57f461d9632027c58b4617a5022d6a30ad2910589184e948861a8bff2a1c1ea8a888bfb486c2eb8d72873f3b7c08b41f5873e283200dc01b03ea0aca1e2c741035344641e241a7834e43340d49054834f06fc0d343c5a5d60f121cfca0122362772165d16f0cc608120dac1c3036a43120fac51d1d11012e95a81d0808f011c02541b183ea0e7c82a81b12199099613282ca8be7445439f878c834f069c82545ed841212fc10145dd8576446a2ebc2db05b22d6a064c4370191057e286815e8b9302dc27e45c18f321e822dcc5850b06140406045a985f20bec52545a783be00b2296c1df0a59168e17588bc898329d41ec8a76868f2aac1ea8ab4808b0d1c260804482cf059c101459f940e0f5c505459997f22f6488d8ad48b2f10d421b8b5a8b2b10dc2188b548b23446c6b7457b9bd635d488d8b5c8aeb3674721911b171d15ae31d81788acf37245a7911b1ad5159678c8a8083fb1d043a4865b08e105de0bb81fc8ac71a5488a86db08e1151e2a38abc8ab727a488d8a608a8f27e4538915b159114de15692468a2f0b3c88d8297218514466be8b6701e2382a285c453089e282a281ca4d231e2a2224fc503093e286a281c29d0536297a27ec4530ecd13ee2298c0a857b0dec15e44f1a242296a273c2ff0e7e3a6c3a444dd95460f5455644db95162a443678a6089b310d42188aba89af16cc896403fa0e2050c01f90e4875f0bfc18492aa838f071c1d744bd8b760eea04fc2cf013d12ee6eb8dd10d9e35b2255c43108663032251ca49046a286a24fc297143912761789302827f04fc0ab4497830246120c9c63b05e614f426a85430b56064a20ac561082a4ca420881570ba21734245805b228911962a180cc873b10cc19e846509fa0e72245c0cd256d11fe07f8681002111f63358561063a143431a88e70c4e173406041838306098a23cc50d22ad11c616a909526e1118626d857e86ab129c1aa443d85b2045a1cdc33d0735108e8c78ddc86ab0d5490943bd88a60ef2207c6bf063d06b60d6831e8793158418e81db1fe2494a1e2c68922210ef62278c14876316a43bc8268874317dc8bc43558eca0caa198cb89058a2dda002c00509390cbe002849681db00140764259800a0962196c0050ca100460028010801b0014006432b800a1c7218fc0050e650a06002920284fb001423f4269800a1cc20d6c0050c9d05c60028646818f161c28e80c702e103f617280fc813b0c6c084853f05d6076c3aa925304e206b404e808b1d1a0ed212dc54f0c2e13641e44255886e2e1a116c2430959010e18d8495031e0a3c0608042842b112425541d58d2a1a5c35886c5235505c689d8604819f0dec02bd18f016e154c34c403980722afc2278aae80732afc0678a0f025600e200fc43500c6007c947403980ae18ec01c4057842a2abc56181d5148227cc5608039257a05c43208a57151a119c3a080570e91085631a803883ab2abc1168ac08317022c115403980722b040ea8179154a0c7c01c8ac103aa2adc29e92bd13e611a43a0868922360d0c5354039819e283c01c8ac303163b1c52b418b83aa062c546821504d22aba10ac2fb13e6))) (q (q (ReplayFast.packedGroup 6 0xe4e1ee80970a7e129402c4305820a0c0c2f788b10d2a1a2435881eb034909f611f830123420ee20bcc30725d905ae31a85610b09054e0e58226823b0f740b541198a96153c140405b85b6169421d805b07c24c3202dc5a51cbd015e02d856b0276016c778805b032604dc08e813102a6394c02b8d331ae22d646ea8de71bbe37b405b811880af016c08e8e53032604c40a980571b0634546c583931af5015e02d8193026e015c5b78d47092e38720a9cbfd181e015c5f1411d80b617ec08e815322b211920a9c11d027637d208ec13104fa016c179813702a6135c04b8545225a05e4897859b0c5e39046158b8d023a366a0a9c05b0c763bc40c9846502a509f602d856b00b63bc40c9824b02a7366c02b8e2880b7054c02d8261888a14ec307405b826209840a984b9027609f4182805b181e38741cd8e2280b7054c13084b9027609f4182805b17fa37b46f3839b81f6171c7c3427d9b4a016c6d8426182a60a8c3154033806613bc114421987b637d20fcc79b0d2a12c20a9c13b0c76054c66d81f90a760f7423f8fa907e907e609d815319b6016c67641538c7604ec0a98d7103f214ec1ee847f1f52109a0fcc13b1ae2016c6c141538262054a08cc5530231054e16b863b027607e42f88219088a137c29d83dd08fe4704303859b04fa0ebc7d4907b084e36946998c71047e075c0a9826084fb086431d847f07ba04ec34984271a6608c46384219827608646f38dd5026e2d6496480f10d161c8c21c813b1b960cf41f883e11bd9086610c81f90be2016c32f8db11c3a0a5c11f813702da2dba10cc1f90be204ec13e8de717fa375422f813702762d646f682191bbd09f602d8e1d181e09f41cd8673099909f609b805b092e2dba0fcc63b027609f422284df0a76181c2cd868d0a822e340fc8df48a83111431d853b0c0e16ac30682ad0a82144c0668fa500591a3613e847f07ba18ec09d824b0d26109c6fa427d827618ac20a824b04fa379c5fe8dd51a6636946ef80b7026e2d649648687222a04846f6427d80b609f2315c13b1bea016c71444cd846e32221cdc39b1a8d123e5b78b7907a62d8a23fc63b088a14ec1ee8541091e181a213c237046631321faccb1046a30f21f7c30b222a1e5c67080ad266e3c1c8d140cf88be033a1edc0211bbd0eae0f585ca868307ac122428981d611fa02bc05b0c76119426684d5085e166c02b8289020604c46158c1d180e305c61185f101e20cf41bd83e10daa0fd2144c34105110e4e2a9837b0d6d0476046911b023a349a1a0c5f102060d0488d86870d164454391839306f6463c36a8d5a8727380c718833d07c20fba1a0cd551c5a381c2138e3c8513358c72085dd1c71015e31d8465026e2c9c5b18b8d16f20f4c1bd86f516f2116c02b41f99b860234720411d857636e202dc28903f210541a083ab0206110402d8ccd1a0e17c467f8cf919ca115c1f08cf506f64b4202dc11d0c760e4c2d98343093214d415b82bf048e016c0458f8f044d0f3615b82bf048e0f6a08ec3ab082a0474366845f0be2199434880870206067c6dd8dbf07c20d5c6dc43ab826e105431d862b171a2cdc2f8834308ee10bc1d58b8516fe2d8c22b83e1067a2de4030837b06a24b347ce922a868307e414483410dde333414b84151a0e131c67f4341851207e41a083cd052e1bda1e6c3cd02621a321e6c263030a093c98886750a1a060c1b084cb0262301a1a0c28903f21bac1a08441010e4a8c343868b222a1c8c8048ce1015a1bc414b8dbb01e236fc1f0904907991bc6220808725461a1c88a8237049e1bc463488b119391bc698886510cea14340c1836109960f321a0c1f905120d0414b862a8683093c09b834103064c4428682630cea06141b086f08dd7047420a8137171a1b363758e46879b36b407d8e0c8067144c0ab9329082200ca0fcc289040204c409b91c1097219cc3308441079a366c6c88cc10be2021c0fc86871b160dec36a8d94879b04dc3398661088204c48e08201079a341c67c85f122361a1c67a837b0daa33fa1e6c1370ce6198409883cd0d1b08dc5d143cd840219cc1e685f108be08dc64b8c9d04323242330c34116210f3611b8ca085170a2c1924341846e2be2144c6cd079a358c65885f10d1a18ec09b8b270206110404382891a2a0d0c28e8d5b1aaa34f422b83e106820dec6a742899a4e0a5c11f8d631ab6171c14486608d1b0e6c25c8d14873732c46aa8137164e021c964868d0e12353c1cd8d3c8def04c45f7462b826e2d221e6c6cd0466341c315802119e90e4e0988be282330dec2f88441020603c41f086d50dfa1a1c38f870f02320f341c983f08deb04c457046f189962d8a366c24b0d9a32c409b8b271a4e19843328687222a22c46ad46cd849608cc666813716221b34377c13117751b3636682a319811b3667f91e919f119860988bd08c5704c41198bba892f177470c427d8466351a0e4c6cd04f902fe0c086c1017e18aa0aecba305362fba01dc5d323aa468c0c086c10392125c0c880bd007600aa05fc0bf017a0574015406782e2198403346eb9856370c68386e7a31a1992311ccdb010e2d62079c62301e5051e0a281470b950fce08c872707e50fe6293812e879f0fe41e7464d887e04ba1a0c7030e120d02008c64d00211b7e36a87888db3143488146d7867a420236ac4552661) (ReplayFast.packedGroup 6 0x138c1c1844508a22b3c28e8bcd1792021c1ce8bc6835301b40cfc1c9033e0e5c20781a90c520b0424b849d026e1974591449d94aa125e21a85ef092e04dc32e8453020a2cac59283e114324a3c91b83c31641125e01c8521067e090c32e87412232124c2cd86e913c50b0620781c9033e0e5c0d48bd508a20b0409b83ff159d0b0622882d507fe018c9068acf0a3a0b0424e41a9978a4cec69b8a4d026e2c6c2e0932305d610d40d486950e82338423483bf1a59103e0e4819f072e103c24b86b7026e1e0c21485450cba2c622a2c2fd08a610d490c8b2518963cbc074452180720bf421a820b01f6292a24bc2eb149a04dc58d8d2f0a8a34c2207cbc505aa2f345e7833f0e821d2488c865b09261a8c2cd851d039a10a45e18b9321610ffe1758496872f19e40cf81c907fe103c22986c7072e32b46ac8d531e76348c1218137164609ec76982ad045a13aa1cbc2fd05aa114c08284350bde14846578cb507c22864105806307764a3c91b80530a1e170c03b83968a4304d42908d5e826b0bf416a8453020a10d42f7833f0c4e082c39f8741046e03ec07b9119053e124c35186c90b3a07b409a46c7833e07241ff8679081e0bf416a8453020a10d42f78a5500720cfc1f08a190c4e297403183bb251e139c91b8a1f0b86143c1e1819d0aae1b1c14f452185fa0b54229843506262864105806307764a3c3a084e700a6149488c800d0b3a124a207cd371a5e0c2c2fd91f1195223842298105086a17bc698833f07c2018c1d6928f26b21cfc38085270a4a14842de85c300ee0f0c20746798392067c1ff8bc517522f54314845105aa07244268435179e018c1dd86270a4a14842de85c30b8e08dc14086ca87ff0ffc33c82d508a610d4375863508521bcc6a98d23116203ec34a83a700a2446414d83d10d46312428e8fa88de70bf421a86f3067e082c3a080fb0d12446465386a3078204dc58c46f385fa0b5422981050bde32bc6928137164a3cbc089919704f603a46a2911518960f742358fa904ee14742e581eb1d711bae1ff86790d6f10d401c82fd041603ec2148a4a8cf334bc698833f0e7e445445884291a350ffe5e29217179a2ea421a8bcf067e1d0434491190d4604dc1e08ace833f19e40cf8ef11a6a07245e983ff1aca17c409b8b29086e0bf4229810511ee355c6ae83e1067e2864947923707860cbe21b82fd08a61cfc3a091150d120cba1ffc137165210dc0e483ff17a50cbe2358125065e11b20cfc1c90d6e1bac0cf8d3505fa486c6ab8cb308a604141c683ff1aca17c437982751aba0f8450c81b307764a3c91b82370b8614541e1829f245e1b1e3b586c68de7114c69484b189ce119a1ffc3ff1ab90cbe93d80ef01d60cba0cfc5b305de114c7d8863b09720a8c1a1851d2536067c37786f31e7612c465392211a3d1bce65a8d591a963504378c087073b0f641ce46ef96563cec58c419f9a8a357c5928caf1a4a021c0cf46eb97a62b3c2d982ef17523ec45e486cd979e040608086648d6f04dc33cc1c90cf204f2346c2e305be114c08284350bde119c3a08689223212b408b8603047a090c0f78a4b06061ac232ec2eb08a6125e21a83c508cd09660298259022903d622991150f2e4014235812526463e2c19980f5077e125a1ffc2fd11ee114c2338a1904161cfc3a0805301ee03ec39486891a52090c18c828f1aa202c452d83ff07c204dc594846d24f603ce01b80f287ff16ec1ff83511a7d0e5e1e181aa871b10dc2188b2285130b74951807f022a00dc14442a58d120e5c1c68117054a1bf224bc037065d0f6e1e186d4839304c41ed81c902662932222c4450cb90f6e09883db039204cc53043db82620f6a1fac741067d0f6e1ed849702660fd41edc13107b51a2e95a85808cef2d4c1eb8b4e8a9b0dec9a743db8266072454981c90a9a11441ed8a888a9b04cc09589e886ab0bac116426988a210dc233874122324a3c2f8810305c2018c30080d106a9037e18485f103ae0b7421b810308424a3c86380630e7e1d043a4854d0b8e14942e5868901a209a406f8114839304c40e4466d812e14fc93a80588cbf1e5c13d462b8a3a1a8a0adc15b00b1183e228844f16f9154614d8afc894b08cc51f43f18b8e11cc39686f2839307241f884a51de22922252c1c907e23bc431d856b08ca299433b8a7087e307242fd83f1149219e425c82a3257a16a45258a5d0cda00e20e4c1c914921294306812b05d600e452d89e31496125c2a88a5c8c1b0bac084831704861f4c7538ead00e9181e17584cc8aa311cc0d4879a894b129431a803914a629541ac833f07c216ec52784d78e7e0d4490844a59462296c52e8039094a4a3423985bb0fa6292a252c79704f604ac4f144a38b760eb20e4c3f1094a29bc0e48a7102823c940cd815f0945072616a84350f8a00e422682fb046a29a419f8741251e431c03181b3223215442a685bd0b8e124c14f84a7039112961f8812b05d600e424b84a509ae27e455e8545878a0cfa26bc12b257a0bac01c84d7067e1d0486381a90b76171c3e989e689af04ac175803913e213360d484b18e821082252d2bd00720bec56483ad0b76171c3e98a80892f3a640a043f187e208cc51943f182560c8c1f883f58282141c4438a1e87e30c8c119926113c2114451e83db8b820b121dcc44508ed0ebe1ee853f1f51)) (q (ReplayFast.packedGroup 6 0x5be5c0845308ce1d043449293254601fc04182dd0e7e4454082824f030a05bc17e8a190a4611ac11b80ad00a60374066818b053e1b240b889d50be203420c5c73f222a139c4588e48819b18d427c8157057e0ac40f18fc5019905be09d845308ce1d0434492a305ba1cfc0b78df722420d046d34185802606e20b7c13b08a6119c39f91151bde22c42148da682d30bf450c862708d604d40f6805302d1058631a86788297129c19541018c721512073c421067e2c32062c435086e2c4a04ac6e3254a2b3203dc0fb074d01be1a2857e802704c41f480128093119c202844f0c8a2a82009c12b0092004c1218ee31702470c8f081d1063612543e985bb0266177c25b85e30bc2119c98086a50e7e1d0416681c70f2e1a2488c806f097e15fc2a48293153d01be5c0809501160f7c080857d077614740de8ac88027058400981d1007201240378b7108ce0f7c9328eef1cc21cfc3a087970d1201ec062910921ea42441f6814c818b074423387412232001c02485e904c601840b7803f044603142c082cd0a3a180c54e407b868e11cc260406f82c2004c13981d1009204cc5c08eef08ce0d3403787410d12060c286835b030a071c2f580e7029600ac0cc807a80df3bbc2f08185009601bc0b7814b238a0934290416f863604a40c5841b069101be2bc8573076a0e1c264404b857e0ac41f1401382c2004c137816f0902473c241924f1a421a940e880491702119c3a4865b026600e40dd86b6802705840248133002609bc352803903a22e0423386b70e92196c1ad81bb00de178c025406f8bd601bc0d841bb8bc217a40e192950375070e4f58a8514ea03a454e41bb8996070483a906507fa40d20b0c1610092001c0dd85b5063604240c281ce8377179c0e941a79b7a11cc721416180922e0401c81d102c216d40b785e50bce177c23386b7044245442a681bb21c6426c1fe90dc82c3004c0e8803900922e042f285df08ce0d6c39f879702c1066603e868c82c30584025c1a7033213942a681c103864152024c2ef0096090c8e1818f0091012e1a18261063618ec286847708220f7c0258128875b37642398d9e868704cc01c826116d60d0c1a385ff05fe0eb42e384c086872dac01c844d08d21cfc3cb834302c105360a68aa2868716cc31d8343093214ac29a8247005a14047c781b0835b06b46ec46b78e7e1e5c0b0469988620cfc1f090928d1b27ac93d8a84845f193c5a04155a51e0eb41179358812b022c1218155012a013c341c1cb070d0cae08284670e7e44543a0830b251e0eb4670900901a2143c26985bd07f60cac91b83c300ee1b4a33cce5709c519a6166921b05a2095c58a462d87ba18b22edc689089e46622dbcf3b16b916be5c18f3b168914165c388b116950ef622683bc84cf429c3a041d188a219a20c2c1850a0a07420e7c5ad04ce073a0a8cfe102a11536885910307fa42820dac1b51ec11326126802c839f164c0e742218362493c264420d85ba10dc08a4161943a11cc5174049863604247f0804904d9031606280c3063604240e981d104420584106454585c6410a1afc3dd05de14ec7d885b70b5e022c1af82290b021394024452d83b60bac35d407b83c201ea241c4830902176a0adc15b027600e2290c04f076513ae22883d70c29138e2c1858507331404027415b81fa07240ad84eb09c614841cc878308661724296452184662ee43c1852089c7072407e815b09d608cc675878309c513ae5fd84eb1ba514b611a8c8e873310cc2e483988a4308d45d044eb886617246ee44e3846a321a266c2351925127611a8b9d03f62e9a24bcae503f62b6a1e2c3c51bc1108e5fb843307aa1852207cb6900422dca1e2cb530226335215cc2eb078906a61198bb282b703f40ad8039081e0ae4130813703510e661198cf285730984719826107ba008472486350d0614fc04b82b90a7214b47598398881f09545ab84530be6108a0d4c1a9060e114c9ac8233016e33cc1ff8b768097012c2c243c79c5e0084721439b8466286405b8307014633da1cbcddb004237aa15cc2b9055a4b7c01c415b81fa07240ad43838e7e1e5c119836f058a2ed20adc03917f608d41198ba102b62ee2160c435086e2b8a12ec43708622b7212ac137007106a621a825482d309742e541018d32371207ec1c9033e2f0408081691a1a06a406a80fd1a323cec68541698392067c5e0845311ba0bf40d482c1026e2c5c21b82d30706345c1cb8d0f02d2445423581250736096434484ea8737114c082833f07c20cbc3a0837b07290e5e0cf82c1020204dc58b81c91782114c1ee83930a1a0ebc92186350a9234642e093228707067c1608137162e06a408088dd03922f0431d856b08ca34446878d19067e0f84197854d0e810b060cf8a488353067c6894101833e0404686813b149104060cf8ca503922f040808d171a2604d46884101833e32940d48b171a260b040808d0e8583067c524863b0a760f747d48237187d06a60cf81371491067e0e4819f05c606a4160813b1de203f41e3803902720bdc1c184cd0dde2b3a1c1cbd31aca34a41cd8d56858304ec51882c107060e5c09d868c872f04e409d89e2870704ec4ff42c1858204ec52d839702760e0c222851d14aa114c5188a510de2293a1cbc1391652138c25c8b2b16462c9458c830b07350b065e98ba917aa) (q (ReplayFast.packedGroup 6 0x4d6405980af03ae3b7c1cf8095010605bc6fb85ef0dc61674008416f860e082c07b9359015e17c40b790c682d304b407380bd049e000c0ad819f060e082c07d82331b522cf406f8da6825b02f4001812d061a090c171824f02b61134233873f0e823b4c09d89f9045a2b22096c0e7017a093c001819f060e056c10580fb02762a044f380df1505039e0b4842902d2039c05e824f0006067c0ad844d08ce0e6c3a0873f048633745828cdf025a08b2073c0bd049e000c0ad80e7061a0b8c121873f0e823b4c684822d162905a61278003033e056c1838168817b093c001815b033e02f409c81370972065c2188185147d02f605e842f02cb18ec23b40bd8376093c001819f060e056c0de82a301ea098425c85bb017a16bc7c3816501f62cf205ec421046602f20dec24f0006067c183815b041603ec15180f5097216ec8638cd0837704ec0dd844516d6093c001819f02b646f40c1c44d08ce1d043448307041603ec53b8665030506ee2228b6b049e000c0cf830702b6082c07d84b9146903ce09b8a4504662a4204acedf012a4a4c951895f01e5065e183820b01f629cc1198a348317093c00181c9242d06161198a8a83070c1c10580fb13cd05be2de801082d3082c07d9359016e33220a2c30726b2082c05b80fb14f1038e18380e282371d043448665046e322a05ec73f0e821e5c3448665075a374a04ad1150bde0414092814704b100ae12181810d824c2c8e9802b017a07841d24003812a04dc001401397e230b42398c248007004c0018095023600e40a2833f141905161918101028a27ec0a8c18302d1051639f8797142a11cc501411b8026000c04a81391409000e04a81370005023e31a93288007025478b84d9012a0bb4001808f0c6a15840ab93290ba2104408d8425090d023e0478003012a040478b803905da05140c28fd11fd60adc15f845308ce1cfc8b58a82811f025409c810102de00e2001c0950272040478b803905da004c0c1850d0ca605a40b78145030a111c08d808f0006166c0a8418588a6119c53b866f150505be5398303243105a61768635019a39e4994415188a6119c3a091190ac9051617e921882030bb40838243062a054498040e3841603ec51a409580260254071814502020a8c5df41018026038c0a2825d012a0a0c5d782ff0201051622980e3012a12e413082a301ea2dac2dd84670e7e44543cb84af1a0622c466840e3812a004c071825d028a004c1418ad5054603d425e8ae4828b004c071825d012a05140098261054603d494f85bb08ce0eec3a092211825051614181452676119c50287410d12199423f8bf4828b0a0c177825717ea188415340e3812a038c0a284b904c20a8c07a8b6b0b760596229846707761cfc5c484f51699051604a828309720a8c5ab85b71679038e04a80e30972098415180f50b7610dc229846714320eec39f8741015a44543448665028a22c471241618be20bf416e843708a604142338a19251e082c39f874109ce014c34480d105120f6c197414595060d7c6da40338ac218c401992b681c7025414182a301c637ac25c8de51e76368a071c437012a038c1858101894603d6177863b0b66182c20986090bd6396c27f40e3812a0a8c21b828308a60bbc2338a930e821a2495181ad00fa14ec1ee8fb10766166c19d86991be102ae229843709ce11a417e80f5028a091204ac0131702038c0558bbd176e2b344fe813b175e04045df845105fe170430d930709a6114456685c10c360b8423380630e82143c3449119022a045c04a83eb0b3a4d3c1c782688203004c5db8bb50c6a055c5dc85bb176210841f084d68157038c5c080ab0202278458a813b160a486c215873f09ce44845814101815605840718b81041e093c0028453020204ec66f85c10be612bc2dd925702c904060888a36815705840718b81020205a45868b0505fa18d498a8157161e2c0c2dd80aa82d3093c080820f000a114c2f9931502cb059466c400585fa0b842f78453020a119c50c820b0e821a2488c80d1022a045c12c86010c060cbc0778073094e0fac00283950ec20e041bd852882c3038c5c08b13148a04ec66e8edf02c2342422984670e7e139c8908cce82c3038c5c0845308ce1cfc88a8429199e22c468040e38026038c0b48ae313ba0b7c09d8ad502c22b9403182ff0a4e08dc56c862d15950586571831d0ac22b6c227840302c22b620b4c0e31702004c0b4816f032e18fc189416f82d20b740718b8100260ef4233874122320254301859b0a3a39840c5416985ba040c0718b810026284c09d8bff02d230b42f8842b07760c9c17f873f0e8216ec11b8689174a4a8c1fb81eb17e209e42e54169863a158460c844f08ce1d043448665182205861ee816081c72e04127810508a6119c39f8741222a44640b781850bde0b7c9528603262e129c0b4813b03760bf4313846b046e07b42e5858d01c609dc12086ca837714742298b5107ba06e45ae832b16ad06e62b081998c6a160a0b4cb8108a6119c3a0911902de061416f8603254a17bc39f9115020a093c4f881110b3a05a44f4418588a6119c39f911513ee04ec5ad8a19046e02b457d847b0a0905be5c0845308ce1d0488c868905ba06140b7401188a6119c3a0873f020a082c9ac80d10b96014c008418b863a158431a93151da21b0a0c2c3c10c05) (ReplayFast.packedGroup 6 0x2f940c2c4f900670ac401940b9814a000c0c280b90b2a0f7431084670e7e1d0488a8689223216640e581d107ba2d545a986cf231e2d6c58d853b0c6215842c1413f9636463c5a940b9830a02e409f845307ba06f4110873f0e821d240f091152232196c5868b0b231e027c36781c28443114c2338541170107863a087492232196c04f823303861b3c5a293151645070e2a0863516524c4c5a5413f830a02e4052825d027e062e0c58bb7176a176c88d418b83160ef4233418b8e821d24344865b2236027c11b823317da2e7c2768bcc827f0f7412e8003159a2b6c22784670e821d2488c865b0216027c119853b0a2618c42428ad3159e161c25a813e8173062c22983dd037a062c1ee8003166a2c045998431143202dc11b80fd15d6158405c80da831702940018ad117c209741ee8bdf089e062c00c4185814a000c0c281c30b2a4cec233873f0e8244543cb86890af607840cb932319c20efc5a9911b1bb507863cb911500062f649918ce1077e35ba0e1c18507a2070c110845303c206141e881c3044209042188b83161a091436d809f046e08cc5a282870ce60e32122d1150f2e338499183bf16e9090617e8453059e000c23381b30e7e1d0414b829d2232073c06d8241251e152405cd3110a1a02e2120cb83169a2c54367847b0466088c5944221814a0974108822108560c9c3a08297053a1a2484a911b183e2fb45cf82238c761a4a110cc2122b630b423f836e84230b3c0528acd15ca114417f81b3046e08cc14b8acb159e078e3398ad2838702940b48453037606f621b81bc83770bf42298003166a2c0459d843100320b4427380a303861cfa0b4c00315a209745d58be708560bfc119816903764a3a0f0c43708ce1d0434481d0837b119c0c5c7410d12062a0c2c0a500060f74202873f0e821e5c34481bd030a165499d857b032e4c8c2a481d107ba2d542628b5b0a76074e2c085e90b05061620287410d120f740c2843703a3162421e4185859e10143a4865b030a4dc414e873f013e0f7400181cf03a2074c11981a11629074e13193110a1a478458e8675007d074622984050e7e445423d8b4508fe131428241cf95fa02f41088aec830b10143a4865b013e1d04052825d030a05945668ad3046611ec56741bd800610143a0868907ba06f42ca81cb965e32dc2c492a2837b10143a08689014a06f40e584370315072e202873f00062c0459d82d10466139c0e1c0fd22422cb20dec40500062b4412e8bab17ce08cc0b49287037708dc07e8bd70a924cdc5ca419795aa446c5fc418b8b1249ea0c2c6890206446c21e9169176e03cc6104165959a08dc56541639522039c54040f385ae17c417f91a500d10296095813101e6059405280f302c503d61198a5481e704c40018039067e1d0434480f30266156a079c13100720cfc3a08689014a072488d80f4814b0fa407980a5026205960998a8a81e704c401c80f3014a058e09884a514a903ce0528131000628fc55e8a6901ce29ec3398237144d029609880f3014a058c228816522361a243a0801882cb04cc0018a6082c704cc54940a581e610c409880a50392446c344874108560c8c93040a581e610c4098816502c60294218800314660eec2dd82370cb1058e00181630d121d040b7c33f007105960b28038814b029488d416985fe17c416981030e7e1d043a487970d12196c9468117004e09e41d5416580060cfc39f87410f2e1a2488d816308e6297a0b1d11b14e103ce0798131026627a2079c0f3026203d2096c2fb05fe2caa07ac9e10466278a079c131007204cc09889e9026227840018131086204cc19f873f0f2e1d2432d80f3046e03d41dd85bb025903d609889f881e703d407980f6825b4cbc4ef40f796ba11cc59e40f5967611cc59640f3813e279a073c4730d1e027a06fc1d1164a2ddc5b684f7066102f6119823515cd02ce2a88b4c815f072c28d408381f60fc2001c0af086a10bc041824f000607240b282c1026e284a057c0df017a02bc1278003033e02cc041815b089a072423387410d1244641198bff05be180c09b83c115a9038e3a086890466490206fc24f017a04dc05780b30106000c0ad844d0392067c23387410d1208cc91f826117e902f60578083031502be09d82e31e5604e4127800302b61134233874122321cfc3cb80af0166020c0e4819f142a431c23985bb1426037c1b48ad30b364a82057c083049e000c0e4819f142a02bc86340b38106093c00181c9176e020c1278003039202cc05e813b175e038c5de82d502b60cfc3a0911923ee124c30193110a1a058c31a859b0a3a11842f540e3854602f6041824f0006056c0e4819f017a2ebc5db8383067d02f609d80b38106093c00181c913f902be2dd80f48107093c001819f017a020c0578435027203ca057c0b3015e093c04182ed017a000c0cf830702b61134105846701f61d0488c8233026e2a44539853306d102ce0598083049e000c0cf815b085204dc07140b3849e020c001819f02b61134233873f026e068452340af8272020e05e8b81015e020c073824f0006067c183815b26b2082c05b80fb085208cc6d040af80da020e07380bd049e000c0cf815b025a05a413a844d08ce1d0488c823301062d6c5ae86170bde0b7c04ac0630a4a0caa041c44d08ce08cc3a091190d121cfc183820b01ee))))) (q (q (q (ReplayFast.packedGroup 6 0xee052801f15aa00cc0568ce10d361e845a982c516360c2c23f859726b1007e052813d007600cc00f80ad086e286200fc03b003e026c05e80a5030a2ecc07180c704962eb428b8bb681c7029411740bd814a00ec00f809b035208cc071409b814a026c0798bb3176a18cc3a4865b013e02f498a8bac81e7029404d80f3086e4c5420a83bd022a1b7437086890e1619940e78468822b027c06285ed17d503ce052809b086e18fc0de80c58396300c1ea8c048137000c0dd914d03a1007e01d801f018a026c052800317561504063cbbd22b62eda04dc10b014a026c3a08233179e0cfc5e6409b8d12446c04d40c5803e00ec05280c5177e2ed40528ba9086e13ac5d840c5814a00ec00f8185014a18fc119836f179603cc1eb8bc6803f00ec13480a50006007c5d580bd0dba1a2488d8bb6817b02945df800317560b4c04f8069175a0a743398b90803f007c052863f086e06bc11b809f014a11fc05c915b17da19cc5cf40b997e219cc5d2401f814a000c5f380a5000608dc5ca82ff07ba0294001847f0a1a007c5f2403b814a04f405e8033015a000c05c845305fa049434a91150d36446436d87a100761894219920707a20f645838233022a09ca01dc453015a0bf409291150e7e1b6c062803b086618cc90383d916c100ee0018b09166208dc04f8af300762d02062c45305fa049434d87a1222a1cfc36d86950d12000c06286330d422c2c5999323046e027c2a48af503e22d0a062cb0916622dcc11b809f0dda4c8c5798b410b761a1205cc0bd014a2b3456c80c501722b640018ad115b6113c31981e10e92080432d8648818b029405e8ad9048202940018ad115b618cc3a4865b02ca027c0f140bd814a04f401980ad02d6114c17e81250d2a445488c86db07ba05fc308866904d2065c04f81c3046602f458182230a1a18d458980c5018d070e04f81c30d9e2c8a0bfc3dd08a602b417e81250d361e8488a86db0d2a44640bf8273162a2bfc0108b0a84e7000c1198b2b0c3a08dc9918ae90a92088c2868b290c5616020bfc453015a0bf409291150db6000c0bf8b01162a0b3c04f806916060a743398ae682ff114c17e8125222a1b6c001817f013e08dc34a911908fe09bc3398afb0d9e2bda137cb4b0d9e2d120f6cb4d0ce62bf20bfc45305fa049488a86db046e0b449b8869b0f421a5488c810516762bac2f886ed02fe2cb413c86b108fe07b43518b3882ff4c8c2a481f082d70294566816b04d205fa0b5c0a5159a05ac0bf42698c6a0f742b081570b9a138a019c0a5006604f2079c437020611a43a087490d12196c23680f324f509862e480fc84bb149c0314257878a373a0d6c1ad1bb20ca46f1424da22a1e5c26840958be20252071c6cd175102e656780e30171086e903821b250d09168c784d11a9506a60d48bc884832b6424b8ace845f2ea45df81fb176908862078b1e842303f40108b3283ef10cc2e441eb87b235e20f0cacd15b22b6c2018ae283a32f743198bde83970f640e541bd88d21d043a4865b0379073e60181cb87ae302a0dec68924f611b4081866501e6304a0ddcbab0cca2f720cbc00302162c020c5cb2b16fa2d9c5c7843502d10616001810b175505fe1198ace82d702940018ad1042211fc1604169860e02dc1eb84fc8157463c3198d2a803302940018bf90b321a243a086210031002e169843705fa114c88d80f10d0e1a243578333222a1e5c0558741053a11ac092861b08d20cfc11c8053077e002c35941618ac6463a09fc2fd1b7a19cc145829d1931046e2b0816b0c6a06e4259848a80f70a5c03d410b846603f2005c6710cfa002a05cc63315b5026e1198bcc8067029400180b916d600cc04d810b08a6119c3a0868900c9042e5ec81970d121d042108bfa813700cc05c8b6b014a2b5422984670e7e445409f803301722d445b580a515aa114c23387412232185c3448003030a15ec5a9845308ce1cfc2f8810516aa0dec36a8b5680cb019466b911b196d0196332820d1ba203c46b6403381722dac001803308a6119c39f87410e92445434491190cb6019404f809b0216446c238811b02c2332c1258cfa82c308cc3328d42823715840c2822919f6046c0c08dbc8217042c08a8233231e2c2a08ac61d163e092c30f410b830a4c54117409b80ca0bf45b58453059e06cc14e84670e92196c04f87410d121c2c082809b2236045408b82510216332c67e8c3b0ce6028c656410b8cca07ac71085f10555026e03282fd16d6114c16781b3053a119c3a4865b013e1d0488c873f039e0e6c085847b16562c7c58e84c30c3e18ec04d410b9682193c59f863b04c6026e28691e10c6d01965b5845308ce1d0488c8a19014a000c04d810b02c20194001820f030a0014661416185a6119c3a091190d1208cc33283c101fa180c0c28d848217000c5988b01262e08cc59c818501f9026e5b5845308ce1d043448a1905fa082c029873f020a000c0dd82d30a46045408b839b01ba00dc04d8073021622b465d8cc5197a05c42f883bb06f619fc36a81f6821719940b08d86806702e45b580a502d205fc0c580b9014a05a40bf800315ba00cc19f8ade80672b343a080e322322b3c27c8033021505fe5b580a5042206f40bf8c0d08ce1d243488665176d06f688d86890e82108419c8c2682d3000c5d58bdd15a205a4119811301fa) (ReplayFast.packedGroup 6 0x98c28683d123c218dc2bf8b4f02b22d9a03fc60f002214f4179863b0c1216ac2a1856b16d63bc40c9807f03be00b428085870afe0f442a4812d030a0c24309418596ba08d457e412d96362cac0968612830704c45688211167505ce21a85ef05fa114c08282cf240e11a410987410e921ac488c865b1e32094c9b8415b853a0a2a019c44f0065053618a932a826b1174146412587ba19b208ec39302390246048852c8133122404c41178c76119208ac0fd1a29042e0f380108157093c0ad40a5849e067a051c2fb0145025618081d480ff0bcc8c4401988b6096a008c0110032042c51f4019803204e4008810b022a004403f810b08a610c423387410d12446c4f0404985b2012203fc011014a006409d89fc8023006409c801102160064052800300fe28343208abb13e229a45c08039155a2a5c210816906a21d0452a909500c2437203fc0190c7a0ba4008810b014a000c5068a6913e2041416b92b92366053400a8aa314aa1a1c04381d7060e3b242e5823f237a29ea024c43101e202aa008c0190272042c00880388077450c19b8ae28023042c01d8431014a000c226833f0e7e1d0488a86892232012416e911b041a199408b8a0114de03ac077809500fe22c42f78c390dc616742a38a5f03de4c54008830701f90126085800313ca02f44fb403b80324ae4218803b024a446c34487410091049600c82e91f064ae432084310646029491d8173253e119c39f8797024a00e40c189e2824b450c3358ade8077029400189e5140200ec532410b82760062055c45304ce119a041d16b247901366c98d971b3a020c6b4403b88a610cc153402581e2013200fc6d50e7d00660558019003e28da00cc0ab00760294085801f003217fc37284531409006600f801901562a4200cc01f0072007c08580ab0032009454580190da2147422680ab073a2a12085c0ab0076007c54340ab8156042c00f803b147610cc2298467024a02ac00f81150e82446452286cf147d049600f8039024a007c0558019147e3c442cd8699067a28e2092c0ab0076007c51d4115800628ca085c0ab014a007c4fe40f587b21012032c45100c903ce21983d9067a03cc3a084630816102423a40f38e0a1c841ba40e3886609846c640ab81e6038c00c813504aa00640018185021602ac08a80f48157000c0858453041e045431a931502ae16ec20b8dbd080602aa08ac115026e0492085c10b0866114c0cb8d93080636220cbc2fd022a082c07d93151ad1061600c80a50c5e10540c280f5826e03d20c2c44905ea182c2cd843314321a6419e81370a1104d607980e30032095401d8003030a387c09a8197035208cc6a141a98c6a4c540ab84a11b5d065e17e81151432082c0568237046603ec6458d4908f636ca09acd85026a36020c2c03b003204dc20a920e81e7038c00c8255014a006400180f3026e28040aaca0d017a284a079c0a5003e105490540e3803e00e4052929f05a200ec00180e302aa06140cb825d01e5065e55e81151591061655481151545055607182fd007649bc00c8185032e3cec119817b14f629540aa8070832f01c450c80ad046e49843288a2e830b0bf49378aab1e7608cc0388a7714a205560c7815481c700ec93780a50006285450082ff01ce280c94783bb01c6482a09fcd93027e355a0bdc5f105fa041419f83e10e7e1c040518a19251e0eec105837b06fa0dfc02984d3035505ae25581cb08c500ee00c816b04d605ec01d801f007211341898a9082ff00e419f8a8a82f7007c001803b02d61d0488c801904d6136a0b5c0a50076007c00c800302d505be28a85570d7e1dc20b5d33b140a2a4c26f8a91086a136c3c487930e1611a41268a8881c716ec2a4819113f500ee01d801f003228fc0b7800314661d0488c86cf09be2912055cd4d262a36da01dc03b0006007c05580e302d600e408a8635046e08cc5138a550a1a15840ab857f0b9a1744027416b94de049617e845305a213640d98a19046e08cc14b80ad145a296c23d8a80822b02f409a40f389b20bf45378abb02c60cfc39f80a309e1038e00f8039015600ec00f838b0006038c079845305a2136404a8aba81e717c417e8453020a10c419f83e10e7e28641cd820b251e1c0402983c300ee14540bd838481c729c4063cac9157a02f61a7833e8157137c00c406585fe06ca01dc019003e137c05280031402284c50684350a161b3c3c9870b0b3e11a2019c3d70989007e09b8019817a007c0528621007610dc01980ad0006006403286870d121a4488a87410f2a33840928469035a0c1c055841504ae0f5425d40ab815634b205ec0a5027a03cc00f80a50c4200ec0818033015a000c05e85fd022a031c0718cd71bd2376c69785ef060e463c0eb91150d36447c15541158006007c01d8033015a045413481659bee37ac8ad8d74817b02b4001847f0a8202f409286950d1215ec04d80210b220e5a08ac43724d103ce00f801881c7446c8ad86871a6a445474840c788a603f42f98e90817b0c2c1838d36813703f488d8d2e807700ec052813c8077029400f8ad508a62c1401980ad00762d4404d80bd16a610cc1ea85c909fa2c6c1818201167902f65ad840304ad026e00f8b5d014a007c56a830b00762d442198033015a2d4c1ea84fc8077007c019803b16ba15042cb80a515aa02b413491fb1635)) (q (ReplayFast.packedGroup 6 0x2cc0b2400f800a147c0058011032611f40ed801f08a601a46f48df71bae37846e685f101660ab4019400b8172001400f845300d210dc008851f08d21cfc3a091150d12026c8c78dcf1b8e376c19e80c91ade0bac05588b10d3214cc6d04005803e002c05c801108fa003c0348011000a03a401b80c50c0e02aa01bc03722b603dc06f83d91c2d00de07e915b01be0f5c6a6400588a601a421b84690e7e4454085800f000a463c11a80110c6a00dc0558783085222c4631403788a601a421b84690e7e44540858005231e08d490387410d1249ec039846d006e11ac06e805322320bf41698103002201342f781730ed21b8c8d681471afe09648b783eb00ce0a94830404d81c603c471740058e821a2423680fd000a03c46ab400f822e0042005c011001e0294007801f01760044034804d0016198c05f40e98c8637fc1eb8e1a817f0b4c229843707fe114c32180bf096238aa05fc6431b65002e034843708a602ec233820f00d2042c002800a809b114c0348437240e11a405687410d1249ec03e80bf01b5002e3a086890e7e083c03482d3021e00440858575009a002c273813e800b0bf421b8119000902fe0348453086e11a43a0868924f601f439f80bb0022083c0858061017e00140269253008a15e42bb81c71bfe3854707817b1c1101366ce8ebd009902fe0348453086e11a490380ad00220bf40c28135005102ee0c98010801f007c00780b9824a0042007c011001e0f4405d845300d210dc05f8783017102fe05f80fd018a10dc50c865d016e133205dc2f30c763bc429e80bb09aa150c7d485870922408428085a6801f01a42298437002211a439f8741222a1a24236800f01d203f410d918f1c7619746c740e981e207f41e38d56801f01a421b845308d21d04344927b00fa11b400882f300d210dc087863b1de214f426a8543001e08242d581df005a14042bf854909d24a1c0e38510817302e4062c0c51afe0f5c6bb40c587aa07aa05fc453086e02e623382fd0e7e046488a87970c86091470d403386f601a421b8103002204b489a80f2803f004400f8131014a00cc5fb8bf507aa0dec23e8c010be2064c5ff929f00d210dc0818bf317f2131409680f31d6a2f62052c53f012e0f7408e80bf04c6143434580da8067007c0348011026211f494f8437018a11a43a08689223211b401990af0dc60bac0528be717ba2f841f5934f06f62f7a052d15b02320bfc6104033802204c423e929f00d210dc06284690e821d2432d868924f601f40c98c19182230240198c1f24a61474096403380d200440c9847d026230b45f28027013e0a7405c401f802204940088183026201a401980ab014a1e0c1de8117086e040c0748bf517fe2fdc5f98bf90bde0dec00f816a81d3045c21b80f505721a7a019c18303160044098811701d22ffc5fb8bd917e600cc5fc40e9802204c408b863500d210dc07a87410e92065c32d8be517b62f5c0748769172a45bc131850d23c2071a07ac0c508d2113c27d80f51809065e3a4865b013e2f0c5f882fb0231062e0088131022e18d403486bd0ba63a5404c841b0896156420f859b086e0314234874122321b8c5f280c9183d060e0088183024a02ac226801102621e0c052818b17ea108c600418b893a08d45cd4183802204940c141858e821d2408c86890cb6446c04f8dbc830701a421b8131077a03140c28183178a300430a8bf6830b0ef407e8bdf0c2a2f9a0c1c62905a610dc08184690e7e1d043a486890cb611b488d8325179a30840acc251033d04d617e829d08dd046616c874114461d22071c0e31b0903de169830708a6463c05b8695212a480206fce011a7607dc6fd40b388a210dc0db408388a210dc041407f97ce01fc22680aa80ff30b41ff8be680d304dc0088131027601a403f8ad516a611f408b8b1b0b2e05a45a7407f80d2004423e80690262004403f8407085e10d400482c116ca2dc45bd8b290a7e0f741eb81350a92066203fc0690262004431a807f04c6143498883af23c245bc0e3819680ff045c092807f030a065a03fcb21163a0f5c0ac4069827601a403f859716ba04c456a8b5300422c6c30780110cee11a439f87971d7a03dc5ab406980d200440928b6a80d301a406f80b300fe062a06fc0df0232060c034860f033a0b5403f8b86830702ac0c140df8022049408c82cf00d2183c06f819d85fa00441dd820b08ce06cc13f873f1d7a2d1a06fc0df023301a40088119012e0f7406d80ad143104663078119033a088208cc119033b3cec2f882fd020a0eec9ac820b08ce4a3c1fd873f246e3af41e18b42823317c417e81050776082c05183fb052a2c82034c0070c1e04c4008810b15ae2b6c3fd8ae500fe0f5c17f84eb15c611a494383a9159e0b543a087492232196c8d68f1900d2129c2c581190d6a08e414e829b0339067e18485f103e50676569804115a1061611a8184832f2c745b08ad703ee2d7a0c2caf502d22b2a0accb21089e03f45948acf15d20a7423483a3072103ce1ec918b067a03cc3a08fc107d610b2096c3d923160cf415e411d8a7e016408e809724a502ce00881310c1e01fc09d8b5d171e2d9c5be8ae5086a0f5c23487410e92446432d8f19235a0e442cd851d016606740e681ed052e2cea059cafd01660a743318b3a80ff04ec008853d0ad618ec5b5807f1f52) (ReplayFast.packedGroup 6 0x146009800514e1010e009801f13c9004e00580128077001456440278186010a009c01f003600140288b81002601fc22884670e7e1d043a487970d12196c01d82d9009210f488d847300fa069c0088063212a147401391471b4500ee00f8051170201fc22884670e82446439f8797002609bc23980488027007c0288b8100fe114423387410d1200ec88d82d90036004402a801305fe01949478119053a15248c08c9880ab006c00881db003e2e0422884670e820c541728083215e04cc60f40138022007c0288b8100fe114423387410d1200ec21e807d0092446c16c91190be2006c18a827500260e2c6f48063212a1b8c28e84a70656015489786730ed20abc852834b051e47842f184cb0acd00ee03f8051003e2e0400d8011009200ec16782ff00ca4a3c14e85492302022201dc01f17021144233873f003600ec5aa912102662b7201dc01f0036001419b8b5b224204cc01d407f80a2007c04d4073803e04f2028c0130ad60042009c01f00362dac0398039089a119c39f87410f2e1a2488c805108e6004400982cf05fe0194947829d0a9201fc8c0818504dd01fe044807f02323262044c01f15ee02f457d4013803601cc00f8b6b0072113423387410d12014400881db0e7e1e5c2399119000a0254187808905ca09bc8b590af0266004a04ac01f015d02263448051003e006c890813303e9014600f8005013215d200fc00b020e006c0088049025604e4044807300a2025417f801f1402284c7b28149086a280c2e383b70751007e02480511e76006c0838011025604e4044809500e6113426c801f1eca052453b817b14f5007e26c801f223217c42268a6f14d20b54301860102f6052a04aca61140a052479d8a7280a301cc00d801102720224024812b020e00145388ac9142a3d940a48435150603ec1a38050811304ac04a8073011201240aa804901ce0bfc16780110036027c05e8a7b23060a2c14e8a26813f0124008801b02c6460c26c82cf145a0a74032409580e60312044c0730092001406340738176006e00d8049801600e200dc04900e6006c0e4800b13c601fc52a407380e6012400d81c9013e006c0e48095001600e405180bd13e22ab42a980888147006c0e480950152002c00880390ad6028a054c00b257a114405580a9085502ae4f781fb13d902a608182cf06121cfc3a087490d12196c8b481590649028e4fb807f1575027e005803913d201fc545409b800a151a04cc005001617ec2a340958092006c0e4800b0072002c0028abd13f201fe05f911a80e704cc00d40498256006e005801b13fe006c024807300fe0254008405580aa2b541aa8be8812b00e422689dd141a0cfc05e85c10e82280423982eb045a280a03fc0730092006c0028ae5184217ec00880390036001405e807e80e70044024801b007227745098ef10c762804506807309a901565ec80bd17f1012605c801b000a285409c8a05141207ec505401f88a6466200dc049003e006c07e8a5514b6456c4f1401b803e012402a8021155a007c024801b00ab114c0028547157a27e4564800305d602ac2f9833f11621d041168a828093007c01c8049012a04e402a409581fa295405e8a5a80ab136400d80a31515006e00d8038809300e426c8005157a29745648011017a0cfc18382f114e21d04105911901f62a0c09c93010cf62a4a00fc01f257204f405c801f803e015407e8a550092278a02acb6b012a0c1c02a9358812b0c1c008853d05e600e40028abd13f201241058a7101f62a0c2d18a2f046a46dc549401f89c2004200dc33f03421cfa004c68905b245a4068832c800b002404c801f0006025400282eb0bea026c18e856107921d540ed91390a7e14bc7f8801b03ba13bc20684110711026e00f8003012a00147b6809b086a17bc04a80050072027c5048a0b076e18d4319837b141a1cfc36a83df1fdd027e04f809b086a002407e8095000a051401c409f8852007a04dc00901fa026c17d801f000602540028039013e3bc49188a1324322a0204fc095003e00141038a13155207dc559409b803e000c04a80051eda02540028039013605fc39f911523d6281204dc01f000602540028039089a081c04d85ff08d21cfc88a80a8803f002400f809987d2072200fc00b002211f4008800901fa045c5378a01086a299c0b48a628013007c00480950022001431a81411e4a0fa408b83590336175c0af8099013e00e421a844d049e16a424f81b2813f16ec04a8011022e001452d8a8102ee28b204cc095000a004401c811701b9007e00580b30013002c0958011001200e42ec847d089a007c05e84dd141a05cc52a401f822e387c0ff84690e92196c04f81170c6a2a0418c85d31d2a1af404c801e8013002c00480c881bb2a4405e8a8a81930254062c24f02fe1d0488c84da817f1a241fa40098892002400840b98bb20042059c095027902be2ad8a8a8153140c502409b9ca217642cb409581aa004203ac18900ea0a42039c59b095101a61a980af0915019e02785830b0e014e2ac86a6809b22c407d8105059e0a5c11f8094803f007c1488495051e02a415782bf0b26081201bc5ef0b4a1c6a019c5d11f49007e2ac841b083d003e1ee853f1f520e4a005c13b000b004400580a5001600440c9847d03b6001400f845300d210dc28f84690e82003c85782ad05d6))) (q (q (ReplayFast.packedGroup 6 0x11f400781151b0601c46bd402980060f8422c804d1ace22c434e83571b0609a4014404da62a00a611981148033000c0048131238200645c28ae116fe000c1f085a5087611642f78b7900522dbc1bd86d5072a1e2438786ad162211f42478b6307962c9a014c0030c6a09a40078b2704662c4200cc1310012000c00c80291c7a307402680651b75013600182d50bde08fc02683051aaa11f467c4065800638b498a8d5500e2381a014c00304be00946118e3119fe11f40144019800600646118e311c4638f41348029a2360aec6ad4019800618d40128e1d04d2003c6aa823319f100260018057001200646cc8e451716392c7138e3f08ae04c4614808122361a1c04c83ef0d5e358200cc1310006015c0d1800303d2002400c802900ca456c0018e3d183a38b470e8161072601d467c406580064c44131850d23c24aa48ad87a3013638f47168473058a071c6dd92ad1aa900a60018e53170a2dbc5bc8ae116fe1aac3678b490f121e5c30d9307058a15242dd8b270322029404a40198006362c5f180210106022403d40098006015c0048b8b1c96000c02b8d990006015c7228e3f07c217c408184571c6e14c41ab400980ca04c4001843f0bde47040048d9b171a391c71c8e4106f601ca004c00303d247047298019010a01dc3d1915b0226186c9838e3d00fe171c00480291b7501de001843f0bde308c60b807718390216001843f0bde2e145bc807716fd00660018e53238210fc16a85ef122a2cdc6ca8d8b17c636441bd83e10daa0e5434387890f361a54387864b034a3c2c983805b003203ac05a808480cb04c4032407786f61b7c3674065800601946cd8b8d1c8e00947204065800614341c5931122de098c8f080770136132c14b80650ce636ec8ad8b4880cb000c04e806517090276001915b212a30740fc8d5480cb000c5bc8ae100ca2c9a04dc00316c6456c703407780ee01ea04cc00300ae327c1c982371a09025600186608107000c59b8d951b06362c5f183930105022633981148107008403a8cc08103000c6cc8055098e3702014c2d300520a2a004c0030f464c1c30d84d30bde1104169810317a231346a788f3053a152c7c58325091a0e9c04086dd01da03e4004407f8006154c11a8c9080f7000c6ca8be31e76359a03bc0031b2a2f8c6c5867300ca0452014c003212a0a7434a8c3d005202b402d407588ae17c4081844304f6044c88a87972012338425793230b860fec3808077078605ba039c6d50c8d019621f85ef08b204141bd82c50f361e7c3d086fd0cae1a6c032407188b2463c1bd835107a602dc8b2406588ae05e42a980b7079d017e0018cc11a0a1b3c67c405b883225c2008c0110071015600191668087000c699821917f9004609c812b000601940088101142229fc02a800300ca0044547805b14860544021405b800601942ec80110256016c0808a8f14222a9c53f82d5087e03ec0388ac700be166c08f86e9145608f414d879c80e3000c03280110256284454782fd020229fc07d845900e2049c0568e99020e0c740f2915e80e3000c34d87a108fa11cc563405b80a2019400881010bf604ac02d4065800629b409c8071001601940018a7f05b604ac0398a1080e3000c008807103b219cc0058043148501c60058065000604ac2f78aa7142210fc082807114864c5c3c48ab106f61b5455c4071800600440958a11262a2b1c0f4831505b6041c17881db074201c40ad8a2a80e7116403d4071a30206040af808a80cb000c562807300ca01c4095800314221aac53f40738256000c0398da517fa3cec0324073800637cc038c01100e2063c2ea829080cb000c008806500e6392c7738003059e116498a807b1b8101ce0088003082a2b1a032c0031be610546fa40118006296409c801080bf3d24300401180060044024805f1486018e0018233151d017e0018a8f000608d43c18a2a80b7000c0288fd3142229fc02acf3b158d01460018ac4803f000c00f4049800629b2008c12b0022006e0018a10802300440018ab914b2000c367801b0f1100de21d83e1006e0e3c02d403b830e098a008c00314b2000c562800300222844082803b158e17c478886d100e213842d8852b1486012453f80fb0b8e0a5c13e40498006290c03a8043846e28aa01dc00305ce007e1198a42803744548c78ab0802304e4005c003151d001671c80038036007c008800305d6076c0058049089a010c084831b04e21d5404e808b227208ac02f8e7d0186147429e8b7100760014028807d1d7249ec0ff934280a3076c175816701950016002803b05fe010c084801b0636004400181db013a007c00582eb04e21d54045822b1cfa14bc086853d0a3a18344fb89df13ce0a6c39d403b800a007c00880430036000c04e81db00160c6c08482eb04e21d54045822b1cfa14f45b8860d0092113408885ff08d21cfc3cb847314e5001600f80110086006c001809d03b6002c18d810905d609c43aa808b045639f429e8b710a3a01242268005068e11a43a0911900a21a8c01d40518022006c005800502222a4a021c0110016006c0888072804f0b241544013809e00b428385808023002c00d801100260b948d9401380860124009873f0841004e009805114c20bfc024844d003600440ed879708e64c1c1888a5f0b76152418a9121029a08ac8ea80271401) (ReplayFast.packedGroup 6 0x1a60d5812a80cb03c404e8231020d000e0018191046a03d201fd2a9007d00e61f0803880c7028c11a80e880bb04c4086405586a200ea028c03b038e45bc0da4031806233bc01fc03f0075004619e803a80170044005403b8076049409d8064809b14bc2ac85828077019402b800703aa04c401d817b026e038c0b18051009a01ac02080bf046a0152028c145011208cc02a8075262a01ca01dc03b02c5012636e829b232d00ee098814503aa00ec34a91190092015411a80bf0f0608cc026404980ae022479d807304d211f403893170099011e02380570021011e02b800a807722c40a240398bde0dec97d86ac805305ac8ad801f0145008e007813c803f04dc008401d8136062c1628082803704e409d800b803604cc00f801d00160664011802905361e0c061402381a2007400a81990046012411f911702e5008e068801b003e0074011807b002a0664175800b05f20b4c0238325005e01f436d851d225e1e5c01c402388fa05040cd815f00b9007600d8051003e0bcc0118317032614f431d9155082204a402e847900760072028c051003e006c068860d0092456c0b9403980d2065a011c1330035007e08c801b003e0fa40cb813300c5007e08c801b003e04cc00580390ce6008a01cc07b002a03440cc81190072197c2394069858a02a200fc01b032e04cc00f401b80d20614046808f003601ec03280a906f6154c35c408f827a01a40c280d1032e0c3c14c80510c8204442aa80490232097c0b9401f803e002a046c069030a006c068808f027a023406a8118811f01a40c2801b01a2065c23e931500720464373819880d3028431a816d032e023c2b0815706a610742e6804f00d2141c2bf416d81a2006c0bb816d009105de050863506ba04f2050c0a1009205dc0cb801b01a205b6054918f0d2a1a240b640a1827a19041508199003605dc0cb807b007202840544177827a044409e80d1034e01ec00d8049236605dc15882af061e117c18591150f2e3384056828f1e0e4b3a0d3c01b01a206640d39115116200e20d3c04902ef1a1c0b6d11b02e505460d38126829f0b5416f8106802b00540288177039a02f40448151038605a2043c1db01ae036410e85370449005602b8015029e04cc10a86a9003603440b981971de20124043911a829f015c08c828302720344099801b00ae065c95c8185011b1994043c687222a463c0544023846e030a00ac057033218ec008802300523bc41dc811902e649940c28015010e1b5c032402380ae002c00880d10c76015c08781d90092008c26a859b011a05ca011c23f02da18ec02b814f004605ca0b6c0570232043c17c8015010e3aa40b6817283b318ec02b8ef103760ee40b98185002a021c9328065067a41f20ebce5700cd075609b800e83a30afc7ee41cf81da03d40638113018907360988094810f061404380d08397072c04e83090109072e17f82fb00f107262f885ef00fd050e08f80e902de456c01b405d8016065c11a80c2807f072401f814300b9072601f81c906e20d8c83241c9a0b60dac87341c387c20d4412441bd85fe3b6a0b6c297047e05b20ddc11500ae046200cc01902dd06de09b8024836705fc14d80c4835f08cc0c441ad8b5a395c12382ad04d906ae04e918f015d06a604b853f07ba0eca001c003084d015e001805682bb000c0ae41a78006188a0d1c00320f5068600181e8833f000c8e0419d8006469a0ccc00314fd065e0018a588323000c658418b80062f420c4c0031ac1061e0018e18830b000c55341838006349a0c0c003169105fe0018db082f7000c6d64179800636920bbc0031b8105d60018dc282e7000c55c416f8006379a0b5c0031aa905a60018e3e82cf000c7204165800633fa0b1c0031c1905860018c2282b7000c5c241598006388a0aac0031bd905460018e448297000c7234149800621b20a2c003180d04fe0018ae0826b000c607412d80062fba095c00317f9049e0018dd4824b000c6e5411f800635c208cc0031485045e0018ccc822b000c682410d80062eea085c00319e904260018cec820f000c66d4103800633e207ec003193903e60018c5a81ef000c62640f5800630f2079c003174503c60018c7081db000c64f40eb80062c42074c00316b1039e0018b8c81c7000c5b140df80062cda06ec00316fd034600189f48197000c65040c98006325a063c00315f103160018c888187000c51540bf800631f205ec0031c6d02ee0018b788173000c71640b3800636e2057c0031bbd02ae0018c908153000c55840a58006351a051c003164d027e0018d4e813b000c699409b8006305a04cc0031b1502560018c288113000c7084085800637d2041c003185502060018e2880ff000c725407b80062b1a03cc0031ac501de0018d0680e7000c7094071800637f2032c003153501560018d3c809b000c672404785fe01e201bc0031be500b62fb85f9005900a60018a8f14fe0a5c536401d85e6064c00e8046804b000c0078d7116b237b400180571be600946f3401987c216940788103006e0fca007c00300ae00240078d991c8a2e2c0988c290052006471b402980060bf431a80571b3201546e091c7047e03ec45885bb0d2e055c362828502ea098c770401980064c5471f85dd1ac1003e0018131238217bc004801900062f8c0018d8b1b2a18d46c880291982)) (q (ReplayFast.packedGroup 6 0x2b40229115007a00ec80280b2808b002c0008687006d00fe0d19253025100f605880b5003e005c221810505aa011c0e491150f2e051c091803b200a12bc991854f0a960f0c38083fb0b1e039407f867f02e20f9414080ef0b423a1201dc1751162052a01cc021005e002400882d5064a1b6c88a805b015a1b74344800b0002007c00b80378b12069201ac23700ed00be09c8021002a05740798047025a020c0a4809b0066002c0088009039200d409b811d002e067c09a83e706f6116c16a8325037a3ff4246802f06661b6c2e285bf0b8e152c2538701063e0fac0704035827208dc0864033804200cc09c818b006a005600a800a806b04e411a80f28067002c019801500c900ce010800b03aa00840088139001604dc3c1801700e202647578048804305e409c812b02aa03ec00488ab02aa04cc057808508b6002430c401580021434131803f2621004e28385010732022c341801280230044023800b006e043c0078047001600dc00a8021037608cc0c4802b046e03b2010c04700fe005409c8095017a198c0108188801304e4004402d815e02a409340258216149c0c3401982720682008c01f002d000609d80190002015c0018035029e0f741e88025005a10fc03380110c0644cc0194035822a06bc01b4025805a10fc012402d814a04241198126804b072c012852700ee042c0c8837b0aa61c4405b805c804b053c30187910e124bd404f80af0466042a00cc019002a000c00083dd026e005c1f3802d004a0492016c3d1020e049c035815106690066098800100ae0f743398019039e0404016401987a20f7402b80010262000c09d8061006a08dc00c403583920424081810d022a042c0b2843f002204141bd80550daa1bec3c4803b0186017c27981c524ca028a00cc3d1020e02bc093803700d610fc293837b099d00060018000801306740d0812a8003006c03783dd07a203640988019001200040348099006a01147bb8235007100d604c82eb23c200d412183e32602179c028403585d6006c0ca8321258e00d42bf804b041100d603d82eb056615e401a8f8f04ca080a000c0d9001214e41758019026e005c09880d7003601bc1ee83d103b6000404380d122be0f34165801523c214742bb857905ee0f9c170826d0b3618143c887950e12196c02c832500a2038c0d9805325e9006609880d900de15b42b9857100120bac29c9253041212440ef8099007a06c2004c3dd003604dc00b8057001202bc0938037010a047c0aa845b003101ce00d81b680e3060c059802102e901be001801b0f0601b602b801f0012050a034c09d010a02bc09380cf0255019e00881690a4e040a029c0c90022031201cc0a5002205aa019c11902cd009600a8033004a044c333817e804b00540128116806701740898120804b0b5474f8f3b235a059429381588007002c05d85fb004a00cc1ee863500a600e4932806d027202e402c806701ae0334034800320c2143405090f680d3023c04690770a1a000a033c63521e218d406b906f019a02fc36c800280b304ac0aa80af02f201ac02a80fb2139014e8e791ed240a01ba019c039006618d404485830b0e15740294033807200cc03680b8806700e409d8635011201640268137006618d4033855d09c500ce01280030272029c01940598c6a14342c28217058e1a02026c0730a32046a01cc1370276005c09c8023001e05e4095816f02aa47a408f402d81e6041401c40258c6a04dc00d80251d320bac016823b009a1a042dc402d81b200b2019c179025605bc0aa80af01220272016c139026e006c23e802500b20f4405d801705c21e0c06a82eb00e208ec01682b70a6e09b428e859b0c0a1e243c78791222a1c8c3848069022200447dd402d8a720acc1758033005a03047a040bb801602ec02b813b006d02ee00a8323017304dc01140ab826e005a01cc0f9018a02ac06480ed01ea03f422a84390b4a00e2051d04d21aa028486b409981e602ac065802101ed025e02d801c80d705bc008812680cb000c032406380c602f4085800b0262008c002806b002e026c13d84190f2e4c1c2dd92570466027a035c00f0015018e031806b0156198c11a809e80c7005c05e809922b602e2011c023008e10a40a140239e4a10a4011401781ba002c06f80eb012e005c051801b00d6018c063409781ba028c09c813f0176037c07580e70cc6025a06ec13d0015028e06e8180812f0084051405980b2025c0be40df803603740c0814101be002c0a280a301d200ac11b80c6828b006c11980e88283002c127813d8036003c07440dd827204fc0ad80fb08b2037445886970caa0f842008055017504e6098800a814f1584053813d00ae00dc09380e9015e0dec23e8107015211049614091816e024202cc1a900b218d401983dd075e075c852403fa3c200fa099c0850b8e05e2090c1310269024622e83e101f6015424d81208003090c17582b303b6024492983150002080a094c117053603d2092c0770226020208cc16b058a02e2088c16b046a0322071c0ab015e0a6c05940d5818a049c11a80a481a314dc8af403b86f200ea061c377007502fe1b9803a81530f4c01d40a186da00ea047c367007502361b2803a80cf18d403340738c6a01ca044c635035900ce31a803280f70ad41614073863a1b0a016c02d043d01c621d844301b9) (q (ReplayFast.packedGroup 4 0x74a00cc0150016000400c804d0276002200cc019001604ec0aa801501e200740c6818f062a0004057836100aa008c0548021024d008e86c81bf20c5006600e818f00320c54010c495009d0066005801f0042007c00b800b02764c54008851d00461e240148139024a448400c4029a62a04e404091210269009e00584430155008e0058c390155007600e85d50abe053200ec315004e0074283856902a5007618a802700460072013c5cf2309008e2a4800b02764c54008851d002a04e4060804f0116053c25f901901e6032c32680c4803b0c5411381d104510066089810c801b002c09d801f0046021409c812b004e010a003c047001a002403180170022002c00781390106116c22180190016001c06d807d034a1a1c34887970f2a007430d8f19062a0184020802b0a92166c0188e69045500360088017001600dc023800900c61a1c88a805b016a106400c8123002e463c348879500220b540e48139033e051c3cb844304ea00bc03c84af264618048d680290b16153c2a583c3094e003436a83b0805f1a1c004847b005e00d489080ca806b00243439121006900be004800b0043198c0074009807200bc019800b0022008400f80170012016c34a9115223209ec0228c3901a6147400a803e801300840048011005e00e400f80170832) (ReplayFast.packedGroup 3 0x4801b000a000c01982430022003c175800b0002007c00b8139001a12b4003879b0d2a02b404b400f8036001400a8064801301cc0054005801604ec002800b000200640dc8009001e161c2f285e1254201b2007c3150002125400940058016000400c81b900120044013801d0a92083c09c80610042003c011800500aa00a405481350102042403a80aa800b0b5409c8005013600940974029802a002c000804721b243f42b7801f21f607040e7402385aa04e40a5816102b20fe40b2400f8cc6024c0074021802a002c00080f102aa02bc01680550045007600580190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32489 : (runProg 6 (evenMask 217) (s32489,get4 s32489 0) p32489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,Z6666,(R u1 Z3 1)⟩,⟨Z1141,(R Z4771 u8 8),Z1141,Z1141⟩,⟨(R Z2211 u44 44),Z5267,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3181 u64 64),(R (R (R Z5761 u100 100) u103 103) u106 106),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z256,Z4261,(R Z7000 u64 64),Z256⟩,⟨Z1376,(R Z4847 u8 8),Z1376,Z1376⟩,⟨(R u113 Z2506 113),(R Z5381 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,(R Z6010 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z618,Z4422,Z7785,Z618⟩,⟨(R u29 Z1564 29),Z5089,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z5497 u107 107),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3668,(R Z6196 u74 74),Z3668,Z3668⟩⟩,⟨⟨Z967,(R Z4595 u106 106),Z967,Z967⟩,⟨(R u45 Z1885 45),(R Z5176 u106 106),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z5618 u106 106),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨Z3857,(R Z6496 u92 92),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4148,(R Z6706 u64 64),(R u65 Z27 65)⟩,⟨Z1186,(R (R Z4789 u8 8) u100 100),Z1186,Z1186⟩,⟨(R u109 Z2321 109),(R Z5297 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3256,(R Z5801 u106 106),Z3256,Z3256⟩⟩,⟨⟨Z294,Z4307,(R (R Z7387 u64 64) u75 75),Z294⟩,⟨(R u29 Z1468 29),(R (R Z4868 u8 8) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2524 49),(R Z5411 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z6048,Z3489,Z3489⟩⟩,⟨⟨(R Z745 u16 16),Z4466,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1604,(R Z5107 u103 103),Z1604,Z1604⟩,⟨Z2743,(R Z5524 u103 103),Z2743,Z2743⟩,⟨Z3708,(R Z6258 u75 75),Z3708,Z3708⟩⟩,⟨⟨Z991,(R Z4644 u103 103),Z991,Z991⟩,⟨Z1949,(R Z5202 u107 107),Z1949,Z1949⟩,⟨Z2963,(R Z5655 u103 103),Z2963,Z2963⟩,⟨Z3885,Z6535,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,(R (R Z6807 u68 68) u92 92),(R u1 Z45 1)⟩,⟨Z1278,(R (R Z4807 u8 8) u107 107),Z1278,Z1278⟩,⟨(R u45 Z2338 45),Z5328,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z5846 u106 106) u112 112),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z334,Z4336,Z7543,Z334⟩,⟨(R u93 Z1494 93),(R (R Z4892 u8 8) u107 107),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),(R Z5438 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,Z6090,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5129,Z1735,Z1735⟩,⟨Z2777,(R Z5550 u100 100),Z2777,Z2777⟩,⟨Z3759,Z6366,Z3759,Z3759⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4686 u107 107),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1990,Z5222,Z1990,Z1990⟩,⟨Z3015,(R Z5700 u112 112),Z3015,Z3015⟩,⟨(R Z3994 u8 8),Z6570,(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4220,(R (R Z6847 u64 64) u68 68),(R u65 Z127 65)⟩,⟨Z1329,(R Z4827 u8 8),Z1329,Z1329⟩,⟨(R u109 Z2424 109),(R Z5353 u100 100),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R (R Z5966 u68 68) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z415 1),Z4377,(R Z7730 u92 92),(R u1 Z415 1)⟩,⟨(R u29 Z1510 29),(R Z5068 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2603 113),(R Z5464 u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,Z6138,Z3618,Z3618⟩⟩,⟨⟨Z923,Z4546,Z923,Z923⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5149 u100 100) u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2822 120),(R Z5579 u112 112),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3810,Z6414,Z3810,Z3810⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4753 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),(R Z5240 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z5730 u103 103),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩,⟨(R (R Z4019 u8 8) u103 103),Z6610,(R (R Z4019 u8 8) u103 103),(R (R Z4019 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4130,Z6674,(R u1 Z11 1)⟩,⟨(R Z1145 u88 88),(R Z4775 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2302 45),(R Z5275 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3206,(R (R Z5772 u100 100) u106 106),Z3206,Z3206⟩⟩,⟨⟨(R Z270 u8 8),Z4266,(R (R Z7216 u74 74) u92 92),(R Z270 u8 8)⟩,⟨Z1383,(R (R Z4851 u8 8) u103 103),Z1383,Z1383⟩,⟨(R u113 Z2511 113),(R Z5385 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,(R Z6018 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4432 u100 100),(R Z7816 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),Z5093,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u120 Z2667 120),Z5508,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3675,(R Z6212 u74 74),Z3675,Z3675⟩⟩,⟨⟨Z971,(R Z4602 u112 112),Z971,Z971⟩,⟨(R u109 Z1906 109),(R Z5182 u107 107),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2893,(R (R Z5625 u103 103) u106 106),Z2893,Z2893⟩,⟨Z3873,(R Z6504 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4162 u106 106),(R Z6722 u68 68),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),(R (R Z4793 u8 8) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2325 109),(R Z5305 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R Z5810 u112 112),Z3260,Z3260⟩⟩,⟨⟨Z298,Z4314,Z7496,Z298⟩,⟨(R u29 Z1476 29),(R Z4874 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2528 49),Z5420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R Z6059 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z776 u75 75),Z4472,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1659,Z5113,Z1659,Z1659⟩,⟨(R Z2757 u56 56),Z5530,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3716,(R Z6272 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4651 u106 106) u107 107),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1966,Z5208,Z1966,Z1966⟩,⟨(R Z2970 u60 60),Z5662,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨(R Z3942 u103 103),Z6546,(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨Z88,Z4194,(R Z6813 u68 68),Z88⟩,⟨(R u93 Z1292 93),(R Z4813 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2365 109),(R Z5333 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3320,(R Z5862 u107 107),Z3320,Z3320⟩⟩,⟨⟨(R Z348 u103 103),(R Z4347 u107 107),(R Z7583 u92 92),(R Z348 u103 103)⟩,⟨(R u93 Z1498 93),(R Z4903 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,(R Z5446 u103 103),Z2575,Z2575⟩,⟨Z3582,(R Z6099 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4518,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5133 u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2787,Z5557,Z2787,Z2787⟩,⟨Z3764,Z6382,Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4692 u107 107),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1998,Z5226,Z1998,Z1998⟩,⟨(R Z3021 u60 60),(R (R Z5710 u100 100) u106 106),(R Z3021 u60 60),(R Z3021 u60 60)⟩,⟨(R Z4000 u8 8),Z6582,(R Z4000 u8 8),(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4231 u107 107),(R Z6852 u68 68),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4831 u8 8) u106 106),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5358 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,(R Z5978 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z465,(R Z4384 u100 100),Z7736,Z465⟩,⟨(R u93 Z1530 93),Z5074,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2613 113),(R Z5474 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z6152,Z3633,Z3633⟩⟩,⟨⟨Z927,Z4551,Z927,Z927⟩,⟨Z1824,(R Z5157 u103 103),Z1824,Z1824⟩,⟨(R u120 Z2867 120),Z5596,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3817,Z6426,Z3817,Z3817⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4757 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2145,Z5247,Z2145,Z2145⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z5736 u106 106),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩,⟨(R (R Z4027 u8 8) u107 107),Z6620,(R (R Z4027 u8 8) u107 107),(R (R Z4027 u8 8) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4136,Z6682,(R u1 Z18 1)⟩,⟨(R u24 Z1149 24),(R (R Z4779 u8 8) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2313 109),Z5283,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z5781 u100 100) u112 112),Z3211,Z3211⟩⟩,⟨⟨Z285,(R Z4276 u100 100),(R (R Z7271 u64 64) u74 74),Z285⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4857 u8 8),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z5392 u103 103) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,(R (R Z6026 u64 64) u68 68),Z3458,Z3458⟩⟩,⟨⟨Z688,(R Z4447 u107 107),Z688,Z688⟩,⟨(R u93 Z1582 93),(R Z5097 u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2687 49),(R Z5514 u106 106),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3684,(R Z6222 u74 74),Z3684,Z3684⟩⟩,⟨⟨Z982,Z4616,Z982,Z982⟩,⟨Z1936,Z5193,Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R (R Z5633 u106 106) u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3877,(R Z6516 u92 92),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4167 u107 107),(R (R (R Z6768 u68 68) u75 75) u92 92),(R u1 Z37 1)⟩,⟨(R u24 Z1202 24),(R Z4799 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2330 45),Z5314,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3292 120),(R (R (R Z5823 u103 103) u107 107) u112 112),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z315,Z4319,(R Z7516 u92 92),Z315⟩,⟨(R u93 Z1486 93),(R (R (R Z4878 u8 8) u103 103) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),(R Z5426 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3521,Z6068,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4487 u106 106),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,(R Z5536 u107 107),Z2768,Z2768⟩,⟨Z3733,(R Z6280 u75 75),Z3733,Z3733⟩⟩,⟨⟨Z999,(R (R Z4656 u106 106) u112 112),Z999,Z999⟩,⟨Z1972,(R Z5212 u100 100),Z1972,Z1972⟩,⟨(R u124 Z2983 124),(R Z5675 u112 112),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨(R Z3980 u8 8),Z6554,(R Z3980 u8 8),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R (R Z6833 u68 68) u92 92),(R u1 Z92 1)⟩,⟨Z1310,(R Z4817 u8 8),Z1310,Z1310⟩,⟨(R u45 Z2385 45),Z5339,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,Z5879,Z3327,Z3327⟩⟩,⟨⟨(R Z352 u103 103),(R Z4352 u112 112),Z7599,(R Z352 u103 103)⟩,⟨(R u29 Z1502 29),Z5060,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),Z5453,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z6114,Z3591,Z3591⟩⟩,⟨⟨Z883,(R Z4527 u106 106),Z883,Z883⟩,⟨Z1770,Z5139,Z1770,Z1770⟩,⟨Z2805,(R Z5564 u103 103),Z2805,Z2805⟩,⟨Z3771,Z6392,Z3771,Z3771⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4707 u112 112),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2030,(R Z5230 u112 112),Z2030,Z2030⟩,⟨(R u124 Z3030 124),(R Z5718 u106 106),(R u124 Z3030 124),(R u124 Z3030 124)⟩,⟨(R Z4008 u8 8),Z6590,(R Z4008 u8 8),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4235 u112 112),(R Z6857 u68 68),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1358 u74 74),(R Z4837 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u49 Z2493 49),(R Z5368 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3382,(R Z5990 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z478,(R Z4400 u107 107),(R Z7740 u64 64),Z478⟩,⟨(R u93 Z1534 93),(R Z5078 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2617 113),Z5480,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,Z6162,Z3642,Z3642⟩⟩,⟨⟨Z933,(R (R Z4558 u100 100) u103 103),Z933,Z933⟩,⟨Z1831,Z5163,Z1831,Z1831⟩,⟨(R u120 Z2872 120),(R Z5603 u112 112),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3824,Z6434,Z3824,Z3824⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z4761 u8 8) u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2158 u44 44),Z5256,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5742 u107 107),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨(R Z4042 u8 8),(R Z6626 u64 64),(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,Z6694,(R u65 Z23 65)⟩,⟨(R u24 Z1155 24),(R Z4785 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2317 109),(R Z5290 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u64 64),(R (R Z5791 u103 103) u112 112),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z290,(R Z4295 u112 112),(R (R Z7344 u75 75) u92 92),Z290⟩,⟨Z1415,(R (R (R Z4862 u8 8) u100 100) u107 107),Z1415,Z1415⟩,⟨(R u113 Z2520 113),(R Z5401 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3464,(R Z6034 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z696,(R Z4451 u112 112),Z696,Z696⟩,⟨(R u93 Z1592 93),Z5103,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2714 113),Z5520,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3691,(R Z6242 u75 75),Z3691,Z3691⟩⟩,⟨⟨Z986,(R (R Z4627 u103 103) u107 107),Z986,Z986⟩,⟨Z1945,(R Z5198 u100 100),Z1945,Z1945⟩,⟨Z2942,(R Z5645 u112 112),Z2942,Z2942⟩,⟨Z3881,(R Z6528 u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u112 112),(R Z6797 u68 68),(R u1 Z41 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z4803 u8 8) u100 100),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u45 Z2334 45),(R Z5319 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u120 Z3299 120),(R (R Z5831 u103 103) u112 112),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4328,Z7531,(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),(R (R (R Z4884 u8 8) u106 106) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),(R Z5433 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3550,Z6082,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4495 u112 112),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2773 120),(R (R Z5543 u100 100) u103 103),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3739,Z6352,Z3739,Z3739⟩⟩,⟨⟨Z1003,(R Z4671 u106 106),Z1003,Z1003⟩,⟨Z1976,(R Z5216 u107 107),Z1976,Z1976⟩,⟨(R Z2997 u106 106),(R (R Z5682 u103 103) u112 112),(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨(R Z3986 u8 8),(R Z6565 u64 64),(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4210,(R Z6840 u68 68),(R u1 Z102 1)⟩,⟨Z1322,(R (R Z4821 u8 8) u112 112),Z1322,Z1322⟩,⟨(R u45 Z2395 45),Z5343,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,(R Z5956 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z394 80),Z4367,(R Z7697 u92 92),(R u80 Z394 80)⟩,⟨(R u29 Z1506 29),Z5064,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2589 49),(R Z5458 u107 107),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,(R Z6128 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z907,(R Z4534 u112 112),Z907,Z907⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5143 u112 112),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2815 120),(R Z5571 u106 106),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3794,(R Z6406 u92 92),Z3794,Z3794⟩⟩,⟨⟨Z1065,Z4731,Z1065,Z1065⟩,⟨Z2041,Z5236,Z2041,Z2041⟩,⟨Z3043,Z5724,Z3043,Z3043⟩,⟨(R Z4015 u8 8),(R Z6599 u64 64),(R Z4015 u8 8),(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4250,Z6946,(R u65 Z221 65)⟩,⟨Z1364,(R (R Z4841 u8 8) u103 103),Z1364,Z1364⟩,⟨(R u49 Z2497 49),(R (R Z5374 u100 100) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3413,(R Z5998 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z530,Z4414,(R Z7767 u64 64),Z530⟩,⟨(R u29 Z1554 29),(R Z5083 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2651 u56 56),(R (R Z5489 u106 106) u112 112),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3651,(R Z6180 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z957,(R (R Z4572 u100 100) u112 112),Z957,Z957⟩,⟨(R Z1840 u44 44),(R (R Z5167 u103 103) u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2880 120),(R (R Z5609 u100 100) u103 103),(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨Z3847,Z6444,Z3847,Z3847⟩⟩,⟨⟨Z1128,(R Z4767 u8 8),Z1128,Z1128⟩,⟨Z2204,(R Z5261 u106 106),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z5753 u100 100) u103 103),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨(R Z4048 u8 8),Z6658,(R Z4048 u8 8),(R Z4048 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4126,Z6668,(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R Z4772 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2212 u44 44),(R Z5268 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3182 u64 64),(R (R (R Z5763 u100 100) u103 103) u112 112),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z264,Z4262,Z7087,Z264⟩,⟨Z1380,(R Z4848 u8 8),Z1380,Z1380⟩,⟨(R u113 Z2508 113),(R Z5382 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3428,(R Z6012 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4424,(R Z7786 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5090,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u120 Z2661 120),(R Z5498 u107 107),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3670,(R Z6198 u74 74),Z3670,Z3670⟩⟩,⟨⟨Z968,(R Z4596 u106 106),Z968,Z968⟩,⟨(R u45 Z1886 45),(R Z5177 u106 106),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z5620 u112 112),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,⟨Z3861,(R Z6498 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4152 u100 100),(R Z6708 u64 64),(R u65 Z28 65)⟩,⟨Z1193,(R Z4790 u8 8),Z1193,Z1193⟩,⟨(R u109 Z2322 109),(R (R Z5298 u107 107) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3257,(R (R Z5802 u107 107) u112 112),Z3257,Z3257⟩⟩,⟨⟨Z295,Z4309,(R Z7490 u92 92),Z295⟩,⟨(R u29 Z1471 29),(R (R Z4869 u8 8) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2525 49),Z5417,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z6050,Z3491,Z3491⟩⟩,⟨⟨(R Z747 u16 16),Z4467,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5108 u106 106),Z1606,Z1606⟩,⟨Z2751,(R Z5525 u106 106),Z2751,Z2751⟩,⟨Z3710,(R Z6260 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z992,(R Z4647 u103 103),Z992,Z992⟩,⟨Z1950,(R Z5203 u112 112),Z1950,Z1950⟩,⟨Z2964,(R Z5656 u106 106),Z2964,Z2964⟩,⟨Z3886,Z6536,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R Z6808 u68 68),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R (R Z4808 u8 8) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2339 45),Z5329,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R Z5852 u106 106),Z3317,Z3317⟩⟩,⟨⟨Z340,(R Z4338 u103 103),(R Z7545 u64 64),Z340⟩,⟨(R u93 Z1495 93),(R (R Z4893 u8 8) u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),Z5441,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,Z6092,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5130 u103 103),Z1736,Z1736⟩,⟨Z2778,(R Z5552 u106 106),Z2778,Z2778⟩,⟨Z3761,Z6368,Z3761,Z3761⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4687 u107 107),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1993,Z5223,Z1993,Z1993⟩,⟨Z3016,(R Z5701 u112 112),Z3016,Z3016⟩,⟨(R Z3996 u8 8),Z6572,(R Z3996 u8 8),(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4224 u103 103),(R Z6848 u68 68),(R u65 Z130 65)⟩,⟨Z1330,(R (R Z4828 u8 8) u100 100),Z1330,Z1330⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5355 u103 103),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3353,(R (R Z5968 u68 68) u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z420 1),Z4378,(R (R Z7732 u64 64) u92 92),(R u1 Z420 1)⟩,⟨(R u93 Z1527 93),Z5071,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2604 113),(R (R Z5466 u100 100) u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z6146,Z3619,Z3619⟩⟩,⟨⟨Z924,Z4547,Z924,Z924⟩,⟨Z1819,(R (R Z5152 u100 100) u112 112),Z1819,Z1819⟩,⟨Z2828,(R Z5580 u112 112),Z2828,Z2828⟩,⟨Z3811,Z6416,Z3811,Z3811⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4754 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2090 45),(R Z5242 u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z5731 u103 103),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩,⟨(R (R Z4020 u8 8) u103 103),Z6612,(R (R Z4020 u8 8) u103 103),(R (R Z4020 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4132,Z6676,(R u1 Z12 1)⟩,⟨Z1146,(R (R Z4776 u8 8) u103 103),Z1146,Z1146⟩,⟨(R u45 Z2303 45),(R Z5277 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3207,(R (R Z5773 u100 100) u106 106),Z3207,Z3207⟩⟩,⟨⟨Z276,Z4269,(R Z7248 u74 74),Z276⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z4852 u8 8) u106 106),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2512 113),Z5388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,(R Z6020 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4438 u103 103),(R Z7842 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5094 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u124 Z2669 124),Z5509,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3677,(R Z6214 u74 74),Z3677,Z3677⟩⟩,⟨⟨Z972,(R Z4603 u112 112),Z972,Z972⟩,⟨Z1924,(R Z5185 u112 112),Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R (R Z5627 u103 103) u112 112),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3874,(R Z6510 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4163 u106 106),(R Z6739 u68 68),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),(R (R Z4794 u8 8) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2326 109),(R Z5306 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,Z5816,Z3261,Z3261⟩⟩,⟨⟨Z299,Z4316,Z7497,Z299⟩,⟨(R u29 Z1483 29),(R Z4875 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2529 49),Z5422,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R Z6060 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4476 u100 100),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2762 120),Z5533,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3719,(R Z6274 u75 75),Z3719,Z3719⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4652 u106 106) u107 107),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1967,Z5209,Z1967,Z1967⟩,⟨(R u124 Z2973 124),(R (R Z5666 u100 100) u107 107),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨(R Z3947 u106 106),Z6548,(R Z3947 u106 106),(R Z3947 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R (R Z6817 u64 64) u68 68),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R Z4814 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2382,(R Z5334 u107 107),Z2382,Z2382⟩,⟨Z3321,(R Z5868 u112 112),Z3321,Z3321⟩⟩,⟨⟨(R Z349 u103 103),(R Z4348 u107 107),(R Z7585 u92 92),(R Z349 u103 103)⟩,⟨(R u93 Z1499 93),Z5057,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),(R Z5447 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3585,(R Z6100 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4520,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u100 100),Z5136,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2801,Z5558,Z2801,Z2801⟩,⟨Z3765,Z6384,Z3765,Z3765⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4702 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1999,(R Z5227 u103 103),Z1999,Z1999⟩,⟨(R Z3023 u60 60),(R (R Z5712 u100 100) u112 112),(R Z3023 u60 60),(R Z3023 u60 60)⟩,⟨(R Z4002 u8 8),Z6584,(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4232 u107 107),(R Z6853 u68 68),(R Z164 u8 8)⟩,⟨(R Z1355 u92 92),(R (R Z4832 u8 8) u107 107),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5361,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3373,(R Z5980 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z466,Z4388,Z7737,Z466⟩,⟨(R u93 Z1531 93),Z5075,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2614 113),(R Z5475 u107 107),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z6154,Z3635,Z3635⟩⟩,⟨⟨Z930,Z4552,Z930,Z930⟩,⟨Z1825,(R Z5158 u106 106),Z1825,Z1825⟩,⟨(R u120 Z2868 120),(R Z5598 u100 100),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3818,Z6428,Z3818,Z3818⟩⟩,⟨⟨(R u24 Z1098 24),(R (R Z4758 u8 8) u100 100),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2146,Z5249,Z2146,Z2146⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z5737 u106 106),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩,⟨(R (R Z4028 u8 8) u107 107),Z6622,(R (R Z4028 u8 8) u107 107),(R (R Z4028 u8 8) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R Z6686 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1151 24),(R Z4782 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2314 109),Z5284,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3228,(R (R Z5782 u100 100) u112 112),Z3228,Z3228⟩⟩,⟨⟨Z287,Z4280,(R Z7312 u75 75),Z287⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4858 u8 8),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2516 113),(R Z5395 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,(R (R Z6028 u64 64) u68 68),Z3460,Z3460⟩⟩,⟨⟨Z689,(R Z4448 u107 107),Z689,Z689⟩,⟨(R u93 Z1583 93),Z5100,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2688 49),(R Z5515 u107 107),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3688,(R Z6224 u74 74),Z3688,Z3688⟩⟩,⟨⟨Z983,Z4619,Z983,Z983⟩,⟨Z1937,Z5194,Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z5636 u106 106),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3878,(R Z6518 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u107 107),(R (R Z6770 u68 68) u75 75),(R u1 Z38 1)⟩,⟨(R u24 Z1203 24),(R Z4800 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2331 45),Z5316,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,(R (R Z5826 u103 103) u107 107),Z3294,Z3294⟩⟩,⟨⟨Z317,Z4322,(R Z7517 u92 92),Z317⟩,⟨(R u93 Z1487 93),(R (R Z4881 u8 8) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),Z5429,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,Z6070,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4488 u106 106),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5119 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2770,(R Z5537 u112 112),Z2770,Z2770⟩,⟨Z3735,(R Z6288 u75 75),Z3735,Z3735⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4666 u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1973,Z5213,Z1973,Z1973⟩,⟨(R u124 Z2985 124),Z5678,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨(R Z3982 u8 8),Z6556,(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4204,(R (R Z6834 u68 68) u92 92),(R u1 Z99 1)⟩,⟨Z1311,(R (R Z4818 u8 8) u103 103),Z1311,Z1311⟩,⟨(R u45 Z2386 45),Z5340,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,Z5919,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z381 80),Z4363,(R Z7622 u64 64),(R u80 Z381 80)⟩,⟨(R u29 Z1503 29),Z5061,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2586 49),(R Z5454 u100 100),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3593,Z6118,Z3593,Z3593⟩⟩,⟨⟨Z894,(R Z4528 u106 106),Z894,Z894⟩,⟨Z1787,(R Z5140 u103 103),Z1787,Z1787⟩,⟨Z2807,(R (R Z5566 u106 106) u107 107),Z2807,Z2807⟩,⟨Z3773,Z6396,Z3773,Z3773⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4708 u112 112),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2031,Z5233,Z2031,Z2031⟩,⟨(R u124 Z3032 124),(R Z5719 u107 107),(R u124 Z3032 124),(R u124 Z3032 124)⟩,⟨(R (R Z4009 u8 8) u100 100),Z6594,(R (R Z4009 u8 8) u100 100),(R (R Z4009 u8 8) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4236 u112 112),(R (R Z6862 u64 64) u68 68),(R u1 Z195 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4838 u8 8),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u49 Z2494 49),Z5371,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3384,(R Z5992 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z483 u12 12),(R Z4401 u112 112),Z7742,(R Z483 u12 12)⟩,⟨(R u93 Z1535 93),Z5079,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2628,(R (R Z5482 u103 103) u107 107),Z2628,Z2628⟩,⟨Z3644,Z6164,Z3644,Z3644⟩⟩,⟨⟨Z934,(R (R Z4560 u100 100) u103 103),Z934,Z934⟩,⟨Z1834,Z5164,Z1834,Z1834⟩,⟨(R u120 Z2874 120),Z5606,(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3825,Z6436,Z3825,Z3825⟩⟩,⟨⟨(R u24 Z1108 24),(R (R Z4762 u8 8) u107 107),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2159 u44 44),(R Z5258 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5745 u112 112),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨(R Z4043 u8 8),(R Z6628 u64 64),(R Z4043 u8 8),(R Z4043 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4144,Z6696,(R u65 Z24 65)⟩,⟨(R u24 Z1158 24),(R Z4786 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2318 109),(R Z5291 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3235 u64 64),(R Z5794 u103 103),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z291,(R Z4296 u112 112),(R (R (R Z7352 u64 64) u75 75) u92 92),Z291⟩,⟨Z1418,(R (R (R Z4863 u8 8) u100 100) u112 112),Z1418,Z1418⟩,⟨(R u113 Z2521 113),(R Z5402 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,(R Z6038 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R Z722 u74 74),(R Z4452 u112 112),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u93 Z1593 93),Z5104,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2731,Z5521,Z2731,Z2731⟩,⟨Z3699,(R (R Z6252 u75 75) u92 92),Z3699,Z3699⟩⟩,⟨⟨Z988,(R (R Z4628 u103 103) u107 107),Z988,Z988⟩,⟨Z1946,Z5199,Z1946,Z1946⟩,⟨Z2946,(R Z5646 u112 112),Z2946,Z2946⟩,⟨Z3882,(R (R Z6532 u64 64) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4182,(R Z6798 u68 68),(R u1 Z42 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4804 u8 8),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u45 Z2335 45),(R Z5320 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z5837 u103 103),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4332 u100 100),Z7536,(R Z323 u8 8)⟩,⟨(R u93 Z1491 93),(R (R Z4887 u8 8) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2553 113),Z5434,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3551,Z6084,Z3551,Z3551⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4496 u112 112),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1712,Z5126,Z1712,Z1712⟩,⟨(R u120 Z2774 120),(R (R Z5544 u100 100) u106 106),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3741,(R Z6358 u92 92),Z3741,Z3741⟩⟩,⟨⟨Z1004,(R Z4672 u106 106),Z1004,Z1004⟩,⟨Z1983,(R Z5217 u112 112),Z1983,Z1983⟩,⟨Z2999,(R (R Z5688 u106 106) u112 112),Z2999,Z2999⟩,⟨(R Z3988 u8 8),(R Z6566 u64 64),(R Z3988 u8 8),(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4211,(R Z6842 u68 68),(R u1 Z103 1)⟩,⟨Z1323,(R Z4824 u8 8),Z1323,Z1323⟩,⟨(R u45 Z2396 45),(R Z5347 u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3339,(R Z5958 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4368,(R Z7699 u92 92),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1507 29),(R Z5065 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),(R Z5459 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3614,Z6130,Z3614,Z3614⟩⟩,⟨⟨Z920,(R Z4535 u112 112),Z920,Z920⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5146,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2817 120),(R (R Z5572 u107 107) u112 112),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3795,(R Z6408 u92 92),Z3795,Z3795⟩⟩,⟨⟨(R u93 Z1070 93),Z4732,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5237 u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z3051 u107 107),(R (R Z5725 u103 103) u106 106),(R Z3051 u107 107),(R Z3051 u107 107)⟩,⟨(R Z4016 u8 8),(R Z6600 u64 64),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨Z244,Z4252,Z6951,Z244⟩,⟨Z1368,(R (R Z4842 u8 8) u106 106),Z1368,Z1368⟩,⟨(R u49 Z2498 49),(R (R Z5375 u100 100) u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3417,(R Z6000 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z531,Z4416,Z7770,Z531⟩,⟨(R u29 Z1555 29),Z5086,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2652 u60 60),(R Z5492 u106 106),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3652,(R Z6182 u74 74),Z3652,Z3652⟩⟩,⟨⟨Z959,(R Z4584 u100 100),Z959,Z959⟩,⟨(R u45 Z1873 45),(R Z5170 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2883 120),(R (R Z5612 u100 100) u112 112),(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨Z3852,(R Z6446 u64 64),Z3852,Z3852⟩⟩,⟨⟨Z1138,(R Z4768 u8 8),Z1138,Z1138⟩,⟨Z2205,(R Z5262 u107 107),Z2205,Z2205⟩,⟨Z3158,(R (R Z5754 u100 100) u106 106),Z3158,Z3158⟩,⟨Z4121,Z6660,Z4121,Z4121⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4127,(R Z6670 u64 64),(R u1 Z7 1)⟩,⟨(R Z1143 u88 88),(R Z4773 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2297 45),(R (R Z5269 u100 100) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R (R Z5766 u100 100) u103 103),Z3183,Z3183⟩⟩,⟨⟨Z265,Z4263,Z7128,Z265⟩,⟨Z1381,(R (R Z4849 u8 8) u100 100),Z1381,Z1381⟩,⟨(R u113 Z2509 113),(R Z5383 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3430,(R Z6014 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R Z7793 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),Z5091,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2663 124),(R Z5501 u112 112),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3672,(R Z6204 u74 74),Z3672,Z3672⟩⟩,⟨⟨Z969,(R Z4599 u107 107),Z969,Z969⟩,⟨Z1894,(R (R Z5178 u107 107) u112 112),Z1894,Z1894⟩,⟨(R u120 (R Z2891 u88 88) 120),Z5623,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,⟨Z3866,(R Z6500 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4156,(R Z6712 u64 64),(R u65 Z29 65)⟩,⟨(R Z1195 u88 88),(R (R Z4791 u8 8) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2323 109),(R Z5301 u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R Z5806 u107 107),Z3258,Z3258⟩⟩,⟨⟨Z296,Z4310,Z7493,Z296⟩,⟨(R u29 Z1472 29),(R (R Z4870 u8 8) u107 107),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2526 49),Z5418,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z6052,Z3495,Z3495⟩⟩,⟨⟨(R Z748 u16 16),Z4468,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5109 u107 107),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2752,(R Z5526 u107 107),Z2752,Z2752⟩,⟨Z3712,(R Z6262 u75 75),Z3712,Z3712⟩⟩,⟨⟨Z993,(R Z4648 u103 103),Z993,Z993⟩,⟨Z1962,Z5206,Z1962,Z1962⟩,⟨Z2965,(R Z5658 u112 112),Z2965,Z2965⟩,⟨Z3914,Z6538,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4188,(R Z6809 u68 68),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R Z4811 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2363 109),(R Z5330 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R (R Z5855 u107 107) u112 112),Z3318,Z3318⟩⟩,⟨⟨Z343,(R Z4340 u103 103),(R Z7556 u64 64),Z343⟩,⟨(R u93 Z1496 93),(R (R Z4896 u8 8) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),Z5442,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z6094,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4514 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R Z5131 u106 106),Z1737,Z1737⟩,⟨Z2780,(R Z5553 u107 107),Z2780,Z2780⟩,⟨Z3762,Z6378,Z3762,Z3762⟩⟩,⟨⟨Z1009,(R Z4688 u107 107),Z1009,Z1009⟩,⟨Z1995,Z5224,Z1995,Z1995⟩,⟨Z3017,(R Z5708 u100 100),Z3017,Z3017⟩,⟨(R Z3997 u8 8),Z6578,(R Z3997 u8 8),(R Z3997 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4226 u106 106),(R Z6850 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨Z1342,(R Z4829 u8 8),Z1342,Z1342⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5356 u106 106),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3357,(R Z5974 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z421 1),Z4380,Z7733,(R u1 Z421 1)⟩,⟨(R u93 Z1528 93),Z5072,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2605 113),(R (R Z5468 u100 100) u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z6148,Z3620,Z3620⟩⟩,⟨⟨Z925,Z4548,Z925,Z925⟩,⟨Z1821,(R Z5155 u100 100),Z1821,Z1821⟩,⟨Z2831,Z5586,Z2831,Z2831⟩,⟨Z3813,Z6418,Z3813,Z3813⟩⟩,⟨⟨Z1091,(R Z4755 u8 8),Z1091,Z1091⟩,⟨Z2107,Z5245,Z2107,Z2107⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z5732 u106 106) u107 107),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩,⟨(R (R Z4022 u8 8) u106 106),Z6614,(R (R Z4022 u8 8) u106 106),(R (R Z4022 u8 8) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4133,Z6678,(R u1 Z15 1)⟩,⟨(R Z1147 u88 88),(R (R Z4777 u8 8) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2306 45),(R Z5278 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,(R (R (R Z5774 u100 100) u107 107) u112 112),Z3208,Z3208⟩⟩,⟨⟨Z281,Z4270,(R (R Z7256 u64 64) u74 74),Z281⟩,⟨(R Z1408 u92 92),(R (R Z4853 u8 8) u107 107),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2513 113),Z5389,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,(R Z6022 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4440 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5095 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z5510,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3680,(R Z6216 u74 74),Z3680,Z3680⟩⟩,⟨⟨Z979,(R Z4604 u112 112),Z979,Z979⟩,⟨Z1930,(R Z5186 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2902 49),(R Z5630 u103 103),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3875,(R Z6512 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z35,(R Z4164 u106 106),(R (R Z6755 u68 68) u74 74),Z35⟩,⟨(R Z1199 u88 88),(R Z4797 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2328 109),Z5312,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R (R (R Z5818 u103 103) u106 106) u112 112),Z3263,Z3263⟩⟩,⟨⟨Z300,Z4317,(R Z7500 u64 64),Z300⟩,⟨(R u93 Z1484 93),(R (R (R Z4876 u8 8) u103 103) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),(R Z5424 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,Z6062,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z805 80),(R Z4484 u103 103),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5115,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2763 120),(R Z5534 u103 103),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3722,(R Z6276 u75 75),Z3722,Z3722⟩⟩,⟨⟨Z997,(R (R Z4654 u106 106) u112 112),Z997,Z997⟩,⟨Z1969,Z5210,Z1969,Z1969⟩,⟨(R u124 Z2976 124),(R (R Z5667 u100 100) u112 112),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨(R Z3978 u8 8),Z6550,(R Z3978 u8 8),(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4197,(R (R Z6829 u68 68) u92 92),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),(R Z4815 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2383 45),(R Z5335 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3323,(R Z5874 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z350 u103 103),(R Z4350 u112 112),(R (R Z7587 u64 64) u92 92),(R Z350 u103 103)⟩,⟨Z1500,Z5058,Z1500,Z1500⟩,⟨(R u49 Z2577 49),(R Z5449 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3587,(R Z6102 u74 74),Z3587,Z3587⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4524 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5137,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2802,(R (R Z5559 u103 103) u106 106),Z2802,Z2802⟩,⟨Z3767,Z6386,Z3767,Z3767⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4703 u112 112),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2001,(R Z5228 u106 106),Z2001,Z2001⟩,⟨(R u124 Z3026 124),(R Z5715 u100 100),(R u124 Z3026 124),(R u124 Z3026 124)⟩,⟨(R Z4004 u8 8),Z6586,(R Z4004 u8 8),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4233 u112 112),(R Z6854 u68 68),(R Z165 u12 12)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z4833 u8 8) u112 112),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5363 u100 100),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3375,(R (R Z5986 u68 68) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z476,(R Z4392 u103 103),Z7738,Z476⟩,⟨(R u93 Z1532 93),Z5076,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2615 113),(R Z5476 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,Z6156,Z3639,Z3639⟩⟩,⟨⟨Z931,(R Z4553 u100 100),Z931,Z931⟩,⟨Z1828,(R Z5159 u107 107),Z1828,Z1828⟩,⟨(R u120 Z2869 120),Z5599,(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3821,Z6430,Z3821,Z3821⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4759 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2156,(R Z5251 u106 106),Z2156,Z2156⟩,⟨Z3105,(R (R Z5738 u107 107) u112 112),Z3105,Z3105⟩,⟨(R (R Z4031 u8 8) u112 112),Z6624,(R (R Z4031 u8 8) u112 112),(R (R Z4031 u8 8) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4139,(R Z6688 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1152 24),(R Z4783 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2315 109),(R (R Z5286 u103 103) u107 107),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3229,(R Z5788 u100 100),Z3229,Z3229⟩⟩,⟨⟨Z288,(R Z4293 u112 112),(R Z7323 u75 75),Z288⟩,⟨(R Z1412 u75 75),(R (R (R Z4860 u8 8) u100 100) u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2518 113),(R Z5396 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z6030,Z3462,Z3462⟩⟩,⟨⟨(R Z694 u16 16),(R Z4449 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z5101,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2693 49),(R Z5516 u112 112),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3689,(R (R Z6232 u64 64) u74 74),Z3689,Z3689⟩⟩,⟨⟨Z984,Z4620,Z984,Z984⟩,⟨Z1940,Z5195,Z1940,Z1940⟩,⟨(R u113 Z2933 113),(R (R Z5638 u107 107) u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3879,(R Z6520 u92 92),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4170 u112 112),(R (R Z6773 u68 68) u75 75),(R u1 Z39 1)⟩,⟨(R u24 Z1206 24),(R Z4801 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2332 45),(R Z5317 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z5827 u103 103) u107 107),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z318,Z4324,(R (R Z7521 u64 64) u92 92),Z318⟩,⟨(R u93 Z1488 93),(R (R Z4882 u8 8) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),Z5430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,Z6078,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z811 80),(R Z4491 u107 107),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2771 120),Z5540,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3737,(R (R Z6292 u64 64) u75 75),Z3737,Z3737⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4667 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1974,(R Z5214 u103 103),Z1974,Z1974⟩,⟨(R u124 Z2987 124),Z5679,(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨(R Z3983 u8 8),Z6560,(R Z3983 u8 8),(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R (R (R Z6838 u64 64) u68 68) u92 92),(R u1 Z100 1)⟩,⟨Z1317,(R (R Z4819 u8 8) u106 106),Z1317,Z1317⟩,⟨(R u45 Z2393 45),Z5341,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3333,Z5942,Z3333,Z3333⟩⟩,⟨⟨Z383,Z4364,(R Z7688 u92 92),Z383⟩,⟨(R u29 Z1504 29),Z5062,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),(R Z5456 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,Z6120,Z3595,Z3595⟩⟩,⟨⟨Z904,(R Z4531 u107 107),Z904,Z904⟩,⟨Z1788,(R Z5141 u106 106),Z1788,Z1788⟩,⟨(R Z2809 u56 56),(R (R Z5567 u106 106) u112 112),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3774,(R Z6398 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1042,Z4729,Z1042,Z1042⟩,⟨Z2032,Z5234,Z2032,Z2032⟩,⟨(R u124 Z3034 124),(R Z5720 u112 112),(R u124 Z3034 124),(R u124 Z3034 124)⟩,⟨(R (R Z4012 u8 8) u100 100),Z6596,(R (R Z4012 u8 8) u100 100),(R (R Z4012 u8 8) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4246,(R Z6872 u68 68),(R u1 Z201 1)⟩,⟨Z1360,(R (R Z4839 u8 8) u100 100),Z1360,Z1360⟩,⟨(R u49 Z2495 49),Z5372,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3385,(R Z5994 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z524,(R Z4403 u112 112),(R Z7747 u64 64),Z524⟩,⟨(R u93 Z1536 93),(R Z5080 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5483 u103 103) u112 112),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3645,(R Z6166 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z936,(R (R Z4564 u100 100) u106 106),Z936,Z936⟩,⟨Z1837,(R (R Z5165 u103 103) u106 106),Z1837,Z1837⟩,⟨(R u120 Z2877 120),Z5607,(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3830,Z6440,Z3830,Z3830⟩⟩,⟨⟨(R u24 Z1111 24),(R (R Z4763 u8 8) u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2161,Z5259,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5746 u112 112),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,⟨(R Z4044 u8 8),Z6654,(R Z4044 u8 8),(R Z4044 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R Z6700 u64 64),(R u65 Z25 65)⟩,⟨Z1160,(R Z4787 u8 8),Z1160,Z1160⟩,⟨(R u109 Z2319 109),(R (R Z5293 u106 106) u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R (R Z5797 u106 106) u112 112),Z3237,Z3237⟩⟩,⟨⟨Z292,Z4305,(R Z7353 u75 75),Z292⟩,⟨Z1424,(R (R Z4866 u8 8) u100 100),Z1424,Z1424⟩,⟨Z2522,(R (R Z5403 u107 107) u112 112),Z2522,Z2522⟩,⟨Z3467,(R Z6040 u75 75),Z3467,Z3467⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨(R u93 Z1594 93),(R Z5105 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2734,(R Z5522 u100 100),Z2734,Z2734⟩,⟨Z3704,(R Z6254 u75 75),Z3704,Z3704⟩⟩,⟨⟨Z989,(R (R Z4631 u103 103) u112 112),Z989,Z989⟩,⟨Z1947,(R Z5200 u103 103),Z1947,Z1947⟩,⟨Z2952,Z5652,Z2952,Z2952⟩,⟨Z3883,Z6533,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4183,(R Z6801 u68 68),(R u1 Z43 1)⟩,⟨Z1254,(R (R Z4805 u8 8) u103 103),Z1254,Z1254⟩,⟨(R u45 Z2336 45),(R Z5322 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3303 124),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z329,Z4333,Z7540,Z329⟩,⟨(R u93 Z1492 93),(R (R Z4888 u8 8) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),(R Z5435 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3555,Z6086,Z3555,Z3555⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4507,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1723,Z5127,Z1723,Z1723⟩,⟨(R u120 Z2775 120),(R (R Z5546 u100 100) u112 112),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3756,(R Z6360 u92 92),Z3756,Z3756⟩⟩,⟨⟨Z1005,(R (R Z4675 u107 107) u112 112),Z1005,Z1005⟩,⟨Z1984,Z5220,Z1984,Z1984⟩,⟨Z3011,(R Z5691 u106 106),Z3011,Z3011⟩,⟨(R Z3990 u8 8),(R Z6567 u64 64),(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4212,(R Z6843 u68 68),(R u1 Z104 1)⟩,⟨Z1327,(R Z4825 u8 8),Z1327,Z1327⟩,⟨(R u45 Z2397 45),Z5350,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3341,(R Z5960 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z408 1),Z4369,(R (R Z7704 u64 64) u92 92),(R u1 Z408 1)⟩,⟨(R u29 Z1508 29),(R Z5066 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2591 49),Z5462,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,Z6132,Z3615,Z3615⟩⟩,⟨⟨Z921,(R Z4536 u112 112),Z921,Z921⟩,⟨(R (R Z1814 u100 100) u103 103),Z5147,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2818 120),(R Z5575 u107 107),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3799,Z6410,Z3799,Z3799⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4751 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u120 Z2072 120),Z5238,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3079 124),(R (R Z5726 u103 103) u107 107),(R u124 Z3079 124),(R u124 Z3079 124)⟩,⟨(R (R Z4017 u8 8) u103 103),Z6606,(R (R Z4017 u8 8) u103 103),(R (R Z4017 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨Z247,Z4254,(R Z6982 u92 92),Z247⟩,⟨Z1369,(R (R Z4843 u8 8) u107 107),Z1369,Z1369⟩,⟨(R u49 Z2502 49),(R (R Z5377 u100 100) u112 112),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3422,(R Z6006 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z533 u12 12),Z4418,(R Z7775 u64 64),(R Z533 u12 12)⟩,⟨(R u29 Z1556 29),Z5087,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5493 u106 106),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3661,(R (R Z6190 u74 74) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z960,(R Z4588 u100 100),Z960,Z960⟩,⟨(R u45 Z1879 45),(R Z5171 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2887 120),(R Z5616 u100 100),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3854,(R Z6448 u64 64),Z3854,Z3854⟩⟩,⟨⟨Z1139,(R Z4769 u8 8),Z1139,Z1139⟩,⟨Z2209,(R Z5263 u112 112),Z2209,Z2209⟩,⟨Z3175,(R (R Z5756 u100 100) u112 112),Z3175,Z3175⟩,⟨Z4122,Z6662,Z4122,Z4122⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4128,(R Z6672 u64 64),(R u1 Z8 1)⟩,⟨(R Z1144 u88 88),(R (R Z4774 u8 8) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2299 45),(R (R Z5272 u100 100) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R (R (R Z5769 u100 100) u106 106) u112 112),Z3205,Z3205⟩⟩,⟨⟨Z267,Z4265,(R Z7207 u74 74),Z267⟩,⟨Z1382,(R Z4850 u8 8),Z1382,Z1382⟩,⟨(R u113 Z2510 113),(R Z5384 u107 107),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R Z6016 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4428,(R Z7807 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5092 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z5502 u112 112),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3674,(R Z6210 u74 74),Z3674,Z3674⟩⟩,⟨⟨Z970,(R Z4600 u107 107),Z970,Z970⟩,⟨(R u109 Z1905 109),(R Z5181 u107 107),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z5624,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,⟨Z3868,(R Z6502 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4160 u103 103),(R Z6721 u68 68),(R u65 Z30 65)⟩,⟨(R Z1196 u88 88),(R (R Z4792 u8 8) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2324 109),(R Z5302 u107 107),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,(R Z5809 u112 112),Z3259,Z3259⟩⟩,⟨⟨Z297,Z4312,Z7495,Z297⟩,⟨(R u29 Z1475 29),(R (R Z4871 u8 8) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2527 49),Z5419,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R Z6058 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z750,Z4470,Z750,Z750⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5110 u112 112),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2754,(R Z5527 u112 112),Z2754,Z2754⟩,⟨Z3715,(R Z6270 u75 75),Z3715,Z3715⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4650 u106 106) u107 107),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1963,Z5207,Z1963,Z1963⟩,⟨(R Z2968 u60 60),Z5661,(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z3922,Z6540,Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4190,(R Z6810 u68 68),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R Z4812 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2364 109),Z5331,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3319,(R (R Z5856 u107 107) u112 112),Z3319,Z3319⟩⟩,⟨⟨Z347,(R Z4344 u106 106),(R Z7578 u92 92),Z347⟩,⟨(R u93 Z1497 93),(R (R Z4897 u8 8) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2574,Z5443,Z2574,Z2574⟩,⟨Z3581,(R Z6098 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4516 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5132 u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2785,(R Z5554 u112 112),Z2785,Z2785⟩,⟨Z3763,Z6380,Z3763,Z3763⟩⟩,⟨⟨Z1019,(R Z4691 u107 107),Z1019,Z1019⟩,⟨Z1996,(R Z5225 u100 100),Z1996,Z1996⟩,⟨Z3018,(R (R Z5709 u100 100) u103 103),Z3018,Z3018⟩,⟨(R Z3998 u8 8),Z6580,(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4228 u106 106),(R Z6851 u68 68),(R (R Z162 u8 8) u12 12)⟩,⟨Z1351,(R (R Z4830 u8 8) u103 103),Z1351,Z1351⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5357 u107 107),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3359,(R Z5976 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4381 u100 100),Z7735,(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1529 93),Z5073,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2612 113),(R Z5473 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z6150,Z3632,Z3632⟩⟩,⟨⟨Z926,Z4550,Z926,Z926⟩,⟨Z1822,(R Z5156 u100 100),Z1822,Z1822⟩,⟨(R Z2839 u103 103),(R Z5593 u112 112),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3816,Z6420,Z3816,Z3816⟩⟩,⟨⟨Z1095,(R Z4756 u8 8),Z1095,Z1095⟩,⟨(R u109 Z2128 109),Z5246,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z5733 u106 106) u112 112),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩,⟨(R (R Z4024 u8 8) u106 106),Z6618,(R (R Z4024 u8 8) u106 106),(R (R Z4024 u8 8) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4134,Z6680,(R u1 Z16 1)⟩,⟨Z1148,(R (R Z4778 u8 8) u107 107),Z1148,Z1148⟩,⟨(R u45 Z2312 45),(R Z5280 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z5777 u100 100) u107 107),Z3209,Z3209⟩⟩,⟨⟨Z282,Z4271,(R Z7259 u74 74),Z282⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z4854 u8 8) u112 112),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2514 113),(R (R Z5391 u103 103) u107 107),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,(R Z6024 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z671,(R Z4443 u106 106),Z671,Z671⟩,⟨(R u93 Z1581 93),(R Z5096 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2682 49),Z5512,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3682,(R Z6218 u74 74),Z3682,Z3682⟩⟩,⟨⟨Z980,Z4615,Z980,Z980⟩,⟨Z1934,Z5192,Z1934,Z1934⟩,⟨(R u49 Z2907 49),(R Z5631 u103 103),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3876,(R Z6514 u92 92),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4166 u107 107),(R (R Z6766 u68 68) u75 75),(R u1 Z36 1)⟩,⟨Z1200,(R Z4798 u8 8),Z1200,Z1200⟩,⟨Z2329,Z5313,Z2329,Z2329⟩,⟨(R u124 Z3291 124),(R (R Z5821 u103 103) u106 106),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z314,Z4318,(R Z7514 u92 92),Z314⟩,⟨(R u93 Z1485 93),(R (R (R Z4877 u8 8) u103 103) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),(R Z5425 u107 107),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z6066,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z806 80),(R Z4486 u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2764 120),(R Z5535 u106 106),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3724,(R Z6278 u75 75),Z3724,Z3724⟩⟩,⟨⟨Z998,(R (R Z4655 u106 106) u112 112),Z998,Z998⟩,⟨Z1971,Z5211,Z1971,Z1971⟩,⟨Z2979,(R Z5673 u106 106),Z2979,Z2979⟩,⟨(R Z3979 u8 8),Z6552,(R Z3979 u8 8),(R Z3979 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4198,(R (R Z6830 u68 68) u92 92),(R u1 Z91 1)⟩,⟨Z1307,(R (R Z4816 u8 8) u100 100),Z1307,Z1307⟩,⟨(R u45 Z2384 45),Z5338,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3325,(R Z5875 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z351 u103 103),(R Z4351 u112 112),Z7588,(R Z351 u103 103)⟩,⟨(R u29 Z1501 29),Z5059,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),Z5452,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R Z6106 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4526 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z5138 u100 100),Z1765,Z1765⟩,⟨Z2804,(R (R Z5561 u103 103) u112 112),Z2804,Z2804⟩,⟨Z3769,Z6388,Z3769,Z3769⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4704 u112 112),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2003,(R Z5229 u107 107),Z2003,Z2003⟩,⟨(R u124 Z3029 124),(R Z5717 u103 103),(R u124 Z3029 124),(R u124 Z3029 124)⟩,⟨(R Z4006 u8 8),Z6588,(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4234 u112 112),(R (R Z6855 u64 64) u68 68),(R (R Z166 u8 8) u12 12)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4836 u8 8),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u49 Z2490 49),(R Z5367 u107 107),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3378,(R (R Z5988 u68 68) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z477,(R Z4396 u106 106),Z7739,Z477⟩,⟨(R u93 Z1533 93),Z5077,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),Z5479,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,Z6158,Z3641,Z3641⟩⟩,⟨⟨Z932,(R Z4556 u100 100),Z932,Z932⟩,⟨Z1830,(R Z5160 u112 112),Z1830,Z1830⟩,⟨(R u120 Z2871 120),(R Z5600 u103 103),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3823,Z6432,Z3823,Z3823⟩⟩,⟨⟨Z1105,(R (R Z4760 u8 8) u103 103),Z1105,Z1105⟩,⟨(R Z2157 u44 44),(R Z5253 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5741 u107 107),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨(R (R Z4032 u8 8) u112 112),(R Z6625 u64 64),(R (R Z4032 u8 8) u112 112),(R (R Z4032 u8 8) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,Z6692,(R u65 Z22 65)⟩,⟨(R u24 Z1154 24),(R Z4784 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2316 109),(R (R Z5287 u103 103) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3232 u64 64),(R (R Z5789 u103 103) u106 106),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z289,(R Z4294 u112 112),(R (R Z7343 u75 75) u92 92),Z289⟩,⟨Z1414,(R (R (R Z4861 u8 8) u100 100) u106 106),Z1414,Z1414⟩,⟨(R u113 Z2519 113),(R (R Z5398 u106 106) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z6032,Z3463,Z3463⟩⟩,⟨⟨(R Z695 u16 16),(R Z4450 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5102,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2708 113),Z5519,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3690,(R Z6238 u75 75),Z3690,Z3690⟩⟩,⟨⟨Z985,(R (R Z4624 u103 103) u106 106),Z985,Z985⟩,⟨Z1943,Z5197,Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z5641 u107 107),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3880,(R Z6524 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4171 u112 112),(R (R Z6795 u68 68) u92 92),(R u1 Z40 1)⟩,⟨(R u24 Z1212 24),(R Z4802 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2333 45),Z5318,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3297 124),(R (R Z5830 u103 103) u112 112),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z320,Z4326,Z7523,Z320⟩,⟨(R u93 Z1489 93),(R (R (R Z4883 u8 8) u106 106) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),Z5432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z6080,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4492 u107 107),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5122 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2772 120),Z5541,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3738,Z6350,Z3738,Z3738⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4668 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1975,(R Z5215 u106 106),Z1975,Z1975⟩,⟨Z2990,(R (R Z5680 u103 103) u106 106),Z2990,Z2990⟩,⟨(R Z3984 u8 8),Z6564,(R Z3984 u8 8),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4208,(R Z6839 u68 68),(R u1 Z101 1)⟩,⟨Z1321,(R (R Z4820 u8 8) u107 107),Z1321,Z1321⟩,⟨(R u45 Z2394 45),(R Z5342 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,(R Z5954 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z388 80),Z4366,(R Z7691 u92 92),(R u80 Z388 80)⟩,⟨(R u29 Z1505 29),(R Z5063 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),(R Z5457 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3596,(R Z6126 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z906,(R Z4532 u107 107),Z906,Z906⟩,⟨Z1789,(R Z5142 u107 107),Z1789,Z1789⟩,⟨(R Z2810 u56 56),(R Z5570 u106 106),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3793,(R Z6400 u64 64),Z3793,Z3793⟩⟩,⟨⟨(R u29 Z1044 29),Z4730,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2035,Z5235,Z2035,Z2035⟩,⟨Z3038,Z5723,Z3038,Z3038⟩,⟨(R Z4013 u8 8),(R Z6598 u64 64),(R Z4013 u8 8),(R Z4013 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4248,(R (R Z6873 u64 64) u68 68),(R u1 Z207 1)⟩,⟨Z1363,(R Z4840 u8 8),Z1363,Z1363⟩,⟨(R u49 Z2496 49),(R Z5373 u100 100),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3390,(R Z5996 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z525,Z4413,(R Z7758 u64 64),Z525⟩,⟨Z1553,(R Z5081 u106 106),Z1553,Z1553⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z5487 u103 103),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3649,(R Z6168 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z941,(R (R Z4568 u100 100) u107 107),Z941,Z941⟩,⟨(R Z1839 u44 44),(R (R Z5166 u103 103) u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2878 120),(R Z5608 u100 100),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3843,Z6442,Z3843,Z3843⟩⟩,⟨⟨Z1114,(R Z4766 u8 8),Z1114,Z1114⟩,⟨Z2203,(R Z5260 u103 103),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5752,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨(R Z4046 u8 8),Z6656,(R Z4046 u8 8),(R Z4046 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,Z6704,(R u65 Z26 65)⟩,⟨Z1167,(R Z4788 u8 8),Z1167,Z1167⟩,⟨(R u109 Z2320 109),(R Z5296 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3254,(R Z5800 u106 106),Z3254,Z3254⟩⟩,⟨⟨Z293,Z4306,(R Z7364 u75 75),Z293⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4867 u8 8) u100 100),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2523 49),(R Z5410 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z6046,Z3488,Z3488⟩⟩,⟨⟨Z741,Z4463,Z741,Z741⟩,⟨(R u93 Z1595 93),Z5106,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2742,Z5523,Z2742,Z2742⟩,⟨Z3707,(R Z6256 u75 75),Z3707,Z3707⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4632 u103 103) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1948,(R Z5201 u106 106),Z1948,Z1948⟩,⟨Z2953,Z5654,Z2953,Z2953⟩,⟨Z3884,Z6534,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4184,(R (R Z6805 u64 64) u68 68),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R (R Z4806 u8 8) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2337 45),Z5327,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3305 120),(R (R Z5845 u106 106) u112 112),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z332,Z4334,Z7542,Z332⟩,⟨(R u93 Z1493 93),(R (R (R Z4889 u8 8) u107 107) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R Z5436 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,Z6088,Z3559,Z3559⟩⟩,⟨⟨Z830,Z4508,Z830,Z830⟩,⟨Z1734,(R Z5128 u100 100),Z1734,Z1734⟩,⟨(R u120 Z2776 120),(R Z5549 u100 100),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3758,Z6362,Z3758,Z3758⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4676 u107 107) u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1987,Z5221,Z1987,Z1987⟩,⟨Z3012,(R (R Z5693 u107 107) u112 112),Z3012,Z3012⟩,⟨(R Z3992 u8 8),(R Z6568 u64 64),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4216 u100 100),(R Z6844 u68 68),(R u65 Z126 65)⟩,⟨Z1328,(R Z4826 u8 8),Z1328,Z1328⟩,⟨(R u45 Z2398 45),Z5351,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R (R Z5962 u68 68) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z414 1),Z4376,(R (R Z7722 u64 64) u92 92),(R u1 Z414 1)⟩,⟨(R u29 Z1509 29),(R Z5067 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2602 113),Z5463,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,Z6134,Z3616,Z3616⟩⟩,⟨⟨Z922,Z4545,Z922,Z922⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5148 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2820 120),(R Z5576 u107 107),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3800,Z6412,Z3800,Z3800⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4752 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),(R Z5239 u103 103),(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z5727 u103 103) u112 112),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩,⟨(R (R Z4018 u8 8) u103 103),Z6608,(R (R Z4018 u8 8) u103 103),(R (R Z4018 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨Z255,Z4258,Z6992,Z255⟩,⟨Z1370,(R (R Z4844 u8 8) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2505 49),(R Z5380 u100 100),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3424,(R Z6008 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z536 u12 12),Z4420,Z7784,(R Z536 u12 12)⟩,⟨(R u29 Z1557 29),Z5088,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z5494 u107 107) u112 112),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3665,(R (R Z6192 u74 74) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z962,(R Z4592 u103 103),Z962,Z962⟩,⟨(R u45 Z1880 45),(R (R Z5173 u106 106) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z5617 u103 103),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z3856,(R Z6494 u92 92),Z3856,Z3856⟩⟩,⟨⟨Z1140,(R Z4770 u8 8),Z1140,Z1140⟩,⟨(R Z2210 u44 44),Z5266,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3176,(R Z5759 u100 100),Z3176,Z3176⟩,⟨Z4123,Z6664,Z4123,Z4123⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32489 ok32489)
