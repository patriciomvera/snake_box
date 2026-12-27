import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s24767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651063988276) (lf 57349) (lf 57349)) (node (lf 4362592287) (lf 774711500521963560) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 137999849668616) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 127555160834104) (lf 3359007) (lf 3359007))) (node (node (lf 30238650327059) (lf 131948912214083) (lf 30238650327059) (lf 30238650327059)) (node (lf 48933166948361) (lf 1135001672419541036) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873101) (lf 17181925432) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424597) (lf 1062963868517204048) (lf 3424597) (lf 3424597))) (node (node (lf 127555161366694) (lf 1135002771930857488) (lf 127555161366694) (lf 127555161366694)) (node (lf 44535388905489) (lf 1135007169977434164) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347153) (lf 17181310984) (lf 141303419347153) (lf 141303419347153)) (lf 13086474256)) (node (node (lf 3691421747) (lf 1135001672419213342) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 112155823800384) (lf 1827019) (lf 1827019)) (node (lf 1693418338862694456) (lf 140749300678670) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 774711505823563816))) (node (node (node (lf 1105927) (lf 10939433024) (lf 1105927) (lf 1105927)) (node (lf 175926223028280) (lf 7527172394363048755240) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577847527) (lf 138001997414412) (lf 16577847527) (lf 16577847527)) (node (lf 3326251) (lf 140753059053672) (lf 3326251) (lf 3326251))) (node (node (lf 1400995) (lf 131948912312387) (lf 1400995) (lf 1400995)) (node (lf 127557309112518) (lf 95663149187118) (lf 127557309112518) (lf 127557309112518)) (node (lf 9298240007368016167084) (lf 138001997561926) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473761)) (node (node (lf 59926403964965) (lf 1080963973643681808) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 1135019264605519924) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1044949469739221000) (lf 68727329415221) (lf 68727329415221)) (lf 10939432976)) (node (node (lf 65424633258007) (lf 5637570590) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604055) (lf 138546787385408) (lf 8523604055) (lf 8523604055)) (node (lf 140754468946156) (lf 108856349229078) (lf 140754468946156) (lf 140754468946156)) (lf 783720904101576748))) (node (node (node (lf 9740205138888510980100) (lf 139651063988288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97926681079912863791333380) (lf 1144006672785342504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608430249) (lf 138000521805862) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391803) (lf 1098992666072973368) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 3489906704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 95663954591790) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 138005219033176) (lf 16175194343) (lf 16175194343)) (lf 3244399)) (node (node (lf 25841409253391) (lf 112156629106704) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003799) (lf 900819985864589366) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800679) (lf 1062940778772611084) (lf 8523800679) (lf 8523800679)) (lf 139651063988240)) (node (node (lf 4362543159) (lf 117653516058654) (lf 4362543159) (lf 4362543159)) (node (lf 1925349) (lf 1135019264605585484) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 1098975077108449316) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 95668450787374))) (node (node (node (lf 1171471) (lf 112161125564492) (lf 1171471) (lf 1171471)) (node (lf 14430036103) (lf 8855256905078282829868) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 138002669371472) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 7674737355146901635140) (lf 3260743) (lf 3260743))) (node (node (lf 31338833174537) (lf 963862685005709328) (lf 31338833174537) (lf 31338833174537)) (node (lf 14966988943) (lf 8855401021365870575662) (lf 14966988943) (lf 14966988943)) (node (lf 1657386792662171728) (lf 108856348950536) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3416479)) (node (node (lf 131403384938639) (lf 1135039055815114768) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287332425) (lf 963870382258569270) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280234678) (lf 140753326931980) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 5637693470)) (node (node (lf 1564851) (lf 6443139102) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 139646433230932) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 1098968476817227812) (lf 3482023) (lf 3482023)) (lf 1135014320159031342)))) (node (node (node (node (lf 1335431) (lf 100066497560630) (lf 1335431) (lf 1335431)) (node (lf 8523341879) (lf 92363272126504) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 138001997414408) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 135251742343224) (lf 3490079) (lf 3490079))) (node (node (lf 10256777044238822162438) (lf 139646433132611) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57730333745161) (lf 9298122878036193493036) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307900154029) (lf 936856482887630916) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424599) (lf 1153055658985029712) (lf 3424599) (lf 3424599))) (node (node (lf 3020251147) (lf 109955995041808) (lf 3020251147) (lf 3020251147)) (node (lf 62128917192777) (lf 5637668916) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 134148203675656) (lf 141303419314353) (lf 141303419314353)) (lf 95668450738192)) (node (node (lf 133053122240674) (lf 95661806960670) (lf 133053122240674) (lf 133053122240674)) (node (lf 2056395) (lf 1135019264605519936) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 140747018534926) (lf 1007723) (lf 1007723)) (lf 92369916002344))) (node (node (node (lf 4764803079) (lf 117653516083264) (lf 4764803079) (lf 4764803079)) (node (lf 581699) (lf 918826688598081576) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 138005084798988) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 140753998577782) (lf 3457325) (lf 3457325))) (node (node (lf 29140078338053) (lf 138551552344160) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175328511995280900106) (lf 1135002771930906670) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298240007367613317292) (lf 1130538759688732742) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195235)) (node (node (lf 11068532857727317475340) (lf 117653516058640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327403610181) (lf 138546787287092) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564533) (lf 1062977062656868360) (lf 7852564533) (lf 7852564533)) (lf 117660831105040)) (node (node (lf 135801968418983) (lf 138546787024926) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 1144052852273938496) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 114355115524118) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 94568939257900))) (node (node (node (lf 9740205152083120300036) (lf 963880284506996808) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1026932878649893058) (lf 9297942734051098345516) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1080992019110461608) (lf 1130517866820010022) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440961) (lf 135247849783352) (lf 3440961) (lf 3440961))) (node (node (lf 100617059377319) (lf 112155286552592) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 900815589428756526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 1130538761970434152) (lf 17114718443) (lf 17114718443)) (lf 3408241)) (node (node (lf 11142328850567594852390) (lf 117653516222480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038939215151126) (lf 1080963973643763766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 17181310988) (lf 7986667575) (lf 7986667575)) (lf 95668450738206)) (node (node (lf 4362543145) (lf 139646432968734) (lf 4362543145) (lf 4362543145)) (node (lf 1990887) (lf 9298122895628379537484) (lf 1990887) (lf 1990887)) (node (lf 17249059068) (lf 1044925280483213348) (lf 17249059068) (lf 17249059068)) (lf 107214061174830))) (node (node (node (lf 25840603750411) (lf 1080976073842098252) (lf 25840603750411) (lf 25840603750411)) (node (lf 48933166964805) (lf 963864884029161516) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930661) (lf 138005085290612) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244363) (lf 936856480538820676) (lf 3244363) (lf 3244363))) (node (node (lf 57728185999397) (lf 94562295316496) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040681615) (lf 1135002771931267118) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363565) (lf 1044925280483049480) (lf 141303419363565) (lf 141303419363565)) (lf 3539325)) (node (node (lf 8781505959783715651726) (lf 92365419511838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 778333) (lf 1080963973644025910) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 78069083848718) (lf 7986913385) (lf 7986913385)) (lf 117660831105054)) (node (node (lf 2056371) (lf 117654187327518) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 1080981565830070358) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 96768163774502) (lf 3211529) (lf 3211529)) (lf 4496818228)))) (node (node (node (node (lf 106663500660870) (lf 1080963977066709046) (lf 106663500660870) (lf 106663500660870)) (node (lf 12819292335) (lf 7379517376979811090472) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 138004547862536) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 140750777352262) (lf 3309861) (lf 3309861))) (node (node (lf 10551960982613777399822) (lf 117654187327555) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455614661) (lf 1144008871808598060) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091597) (lf 138001863344196) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391835) (lf 140753863868504) (lf 3391835) (lf 3391835))) (node (node (lf 11745468587) (lf 6442876944) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755400) (lf 138546787123252) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 107758045659144) (lf 16577896691) (lf 16577896691)) (lf 100066497314832)) (node (node (lf 93091568025198314593337380) (lf 95663954444318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 131948912214080) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 936838887815544854) (lf 2056427) (lf 2056427)) (lf 963877533915988008))) (node (node (node (lf 4764917767) (lf 13087014976) (lf 4764917767) (lf 4764917767)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 7584161895) (lf 1130512367651176462) (lf 7584161895) (lf 7584161895)) (node (lf 3506479) (lf 1044942872669356088) (lf 3506479) (lf 3506479))) (node (node (lf 125905692598437) (lf 1135039058432458864) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925323) (lf 7896026214343152943150) (lf 1925323) (lf 1925323)) (node (lf 69826572574823) (lf 1130533262801600592) (lf 69826572574823) (lf 69826572574823)) (lf 3424615)) (node (node (lf 130303739125925) (lf 139646432968720) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308436063486623812) (lf 1135024762163740724) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 138554908754148) (lf 140753863868424) (lf 138554908754148) (lf 138554908754148)) (lf 13087014928)) (node (node (lf 135252682399922) (lf 963870381587218462) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585320401457348696) (lf 8855355999663247949896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953151) (lf 747687701855387684) (lf 141304358953151) (lf 141304358953151)) (lf 963864889196724268))) (node (node (node (lf 111062084075659) (lf 1135017068199903304) (lf 111062084075659) (lf 111062084075659)) (node (lf 12027664485213765386246) (lf 94563637559340) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992018976014504) (lf 1130534359494672422) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3547567) (lf 140753058463800) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 131948911771664) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062963875027697860) (lf 8855355985369596788782) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773452463) (lf 1130537662861443182) (lf 140203773452463) (lf 140203773452463)) (lf 3252619)) (node (node (lf 105015240155303) (lf 139646433132560) (lf 105015240155303) (lf 105015240155303)) (node (lf 122060220809414) (lf 918834385179476022) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204310421719) (lf 107758045659148) (lf 140204310421719) (lf 140204310421719)) (lf 100066497314846)) (node (node (lf 499739) (lf 1144024264971190302) (lf 499739) (lf 499739)) (node (lf 1925315) (lf 9298239989218691383372) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139)) (lf 95663149137955))) (node (node (node (lf 95667109314694) (lf 1144026466477916236) (lf 95667109314694) (lf 95667109314694)) (node (lf 44535120453641) (lf 1144008871808335916) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 138001863180344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440973) (lf 1062957271447437380) (lf 3440973) (lf 3440973))) (node (node (lf 10920940896786378440740) (lf 1144008871808172048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 999913480043151502) (lf 9372080992216517935150) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192074449) (lf 91263223513096) (lf 132507192074449) (lf 132507192074449)) (lf 3441023)) (node (node (lf 132503030849709) (lf 819749693805658142) (lf 132503030849709) (lf 132503030849709)) (node (lf 761883) (lf 9372026953419035902006) (lf 761883) (lf 761883)) (node (lf 7986815033) (lf 1044913185855029262) (lf 7986815033) (lf 7986815033)) (lf 131952334995486)) (node (node (lf 4362575917) (lf 131948912312350) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 9372026971011221946454) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 1044926379994841126) (lf 3293453) (lf 3293453)) (lf 117653516083252)))) (node (node (node (node (lf 2483134469) (lf 109955995140131) (lf 2483134469) (lf 2483134469)) (node (lf 1441187619047702584) (lf 963862685005905960) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 17181925384) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 129754184122456) (lf 3260711) (lf 3260711))) (node (node (lf 352291) (lf 1135024764781297750) (lf 352291) (lf 352291)) (node (lf 1044949476249747652) (lf 819750793317351470) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573)) (node (lf 3318163) (lf 9076897092324469669996) (lf 3318163) (lf 3318163))) (node (node (lf 15772016811) (lf 100059853537296) (lf 15772016811) (lf 15772016811)) (node (lf 16174948553) (lf 112155823800372) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 108857557303304) (lf 16577880243) (lf 16577880243)) (lf 4496818192)) (node (node (lf 31339772698647) (lf 100059182432286) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 1080981565829988416) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 11811618838) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 1080971124227833896))) (node (node (node (lf 13356032135) (lf 138546787147840) (lf 13356032135) (lf 13356032135)) (node (lf 46734412161093) (lf 1144006672785244200) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 138001997414422) (lf 7047028777) (lf 7047028777)) (node (lf 3359031) (lf 114355115524152) (lf 3359031) (lf 3359031))) (node (node (lf 125355869642914) (lf 1144052856904466556) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 900815587818078254) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 138004279394392) (lf 69826438291503) (lf 69826438291503)) (lf 3359083)) (node (node (lf 129754184655018) (lf 1080973869248479248) (lf 129754184655018) (lf 129754184655018)) (node (lf 48934106587159) (lf 139646433230900) (lf 48934106587159) (lf 48934106587159)) (node (lf 16913440996) (lf 936838887815544844) (lf 16913440996) (lf 16913440996)) (lf 138546787147792)) (node (node (lf 35737953558581) (lf 1144014369366392862) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 1144024264971386952) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 96768029556772) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1080971124496269356))) (node (node (node (lf 81000834017446539126980612) (lf 112155823800387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14430052551) (lf 1135001672419278892) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 11812167736) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 140753461166136) (lf 3293509) (lf 3293509))) (node (node (lf 1384489) (lf 92363272028176) (lf 1384489) (lf 1384489)) (node (lf 129756332400836) (lf 1080959575597416494) (lf 129756332400836) (lf 129756332400836)) (node (lf 1974385) (lf 140754334695542) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 131404458762415) (lf 1144031961552699408) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951430) (lf 9371864823832450269238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323383) (lf 17180590092) (lf 140204310323383) (lf 140204310323383)) (lf 109964249595934)) (node (node (lf 516123) (lf 1080976068271767582) (lf 516123) (lf 516123)) (node (lf 8929278100447367282850) (lf 1135024762163740756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 8781587017975575740452) (lf 3326211) (lf 3326211)) (lf 95663954616366))) (node (node (node (lf 44531361882121) (lf 10939531348) (lf 44531361882121) (lf 44531361882121)) (node (lf 48933703852101) (lf 918828888426643500) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162339885) (lf 138004682096696) (lf 59930162339885) (lf 59930162339885)) (node (lf 3211601) (lf 1044943972181147718) (lf 3211601) (lf 3211601))) (node (node (lf 128104984289447) (lf 95663149137936) (lf 128104984289447) (lf 128104984289447)) (node (lf 1071978770662473870) (lf 100061195714612) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507191877809) (lf 11811618824) (lf 132507191877809) (lf 132507191877809)) (lf 10939531331)) (node (node (lf 131953275027628) (lf 94563637493790) (lf 131953275027628) (lf 131953275027628)) (node (lf 778267) (lf 109957605818432) (lf 778267) (lf 778267)) (node (lf 7852466233) (lf 7674593210272011567118) (lf 7852466233) (lf 7852466233)) (lf 138551552344094)) (node (node (lf 8389107757) (lf 1144046255204073502) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 1144052852273938528) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 1153055656166457382) (lf 3457297) (lf 3457297)) (lf 131952334995508))))) (node (node (node (node (node (lf 90117) (lf 100066497396790) (lf 90117) (lf 90117)) (node (lf 8523358271) (lf 774711501327269928) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 16845766664) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 129754184122424) (lf 3408159) (lf 3408159))) (node (node (lf 47830836371475) (lf 138549404860500) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729259970569) (lf 1144008871808499756) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 891820483057057819) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490133) (lf 140751447720016) (lf 3490133) (lf 3490133))) (node (node (lf 127555161366692) (lf 1144009971319816208) (lf 127555161366692) (lf 127555161366692)) (node (lf 62128917192781) (lf 1144014369366392884) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347121) (lf 5906038792) (lf 141303419347121) (lf 141303419347121)) (lf 92369915805712)) (node (node (lf 3557187603) (lf 1144008871808172062) (lf 3557187603) (lf 3557187603)) (node (lf 2056415) (lf 963882476215304256) (lf 2056415) (lf 2056415)) (node (lf 1693417238545760312) (lf 78071231610894) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 783718705078321192))) (node (node (node (lf 1006706695) (lf 5637693504) (lf 1006706695) (lf 1006706695)) (node (lf 175926223011896) (lf 900812290088566824) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911047) (lf 138002668584972) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 1108015262517346412) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 131954482479200) (lf 1466531) (lf 1466531)) (node (lf 127557309112516) (lf 963865983540690990) (lf 127557309112516) (lf 127557309112516)) (node (lf 8855504637150434525356) (lf 1130531063107223622) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3490145)) (node (node (lf 59926403915789) (lf 109955995140112) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933395) (lf 1144026463994478644) (lf 5704933395) (lf 5704933395)) (node (lf 64329148440629) (lf 140751447654408) (lf 64329148440629) (lf 64329148440629)) (lf 5637693456)) (node (node (lf 65424633159703) (lf 117653515960350) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 139646433230912) (lf 6376054815) (lf 6376054815)) (node (lf 139105000128748) (lf 114354578456598) (lf 139105000128748) (lf 139105000128748)) (lf 878297596391964716))) (node (node (node (lf 79791760605864921497911300) (lf 918844288233209928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97926681115941660810297348) (lf 783720896652492844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 137999849816102) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 140751447654456) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553314) (lf 100059182252048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100344827939109294114947140) (lf 1080959575597252654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 17181925464) (lf 17114734831) (lf 17114734831)) (lf 3285391)) (node (node (lf 61026049810471) (lf 1080976068271767568) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 100061195796534) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 11811618828) (lf 8523800663) (lf 8523800663)) (lf 92369915805726)) (node (node (lf 35737953542185) (lf 6442975262) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990885) (lf 1144026463994544204) (lf 1990885) (lf 1990885)) (node (lf 141304359002353) (lf 140749300858916) (lf 141304359002353) (lf 141304359002353)) (lf 819750800632234030))) (node (node (node (lf 17043571204107) (lf 112156629106755) (lf 17043571204107) (lf 17043571204107)) (node (lf 8486466154191170060422) (lf 900814488306450476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 16845766744) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293511) (lf 891820484265033796) (lf 3293511) (lf 3293511))) (node (node (lf 57728185999399) (lf 92365419511824) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040730767) (lf 9298122879135705120814) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792662138960) (lf 747687700647411720) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3441021)) (node (node (lf 7010555477762724118670) (lf 1144052852273938448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510288981) (lf 8855401025763917086774) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 140753863868428) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 13086916638)) (node (node (lf 1564843) (lf 131948912214046) (lf 1564843) (lf 1564843)) (node (lf 7852630117) (lf 1135039055815114836) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 140748494929956) (lf 3547567) (lf 3547567)) (lf 1144009973803499566)))) (node (node (node (node (lf 1597575) (lf 963870386754863158) (lf 1597575) (lf 1597575)) (node (lf 4228243487) (lf 92364614303784) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 138002668584968) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 17181311032) (lf 3522847) (lf 3522847))) (node (node (lf 253979) (lf 139651063988308) (lf 253979) (lf 253979)) (node (lf 99135754527527676485877828) (lf 9371909854331165917228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104396091621) (lf 1130517868833275972) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490135) (lf 1108015258624950360) (lf 3490135) (lf 3490135))) (node (node (lf 7181017131) (lf 112155286732816) (lf 7181017131) (lf 7181017131)) (node (lf 53331750363153) (lf 117653516058676) (lf 53331750363153) (lf 53331750363153)) (node (lf 132506789224625) (lf 17180327944) (lf 132506789224625) (lf 132506789224625)) (lf 107214061027344)) (node (node (lf 64324987412517) (lf 918829986595848222) (lf 64324987412517) (lf 64324987412517)) (node (lf 137453853360330) (lf 1144026463994478656) (lf 137453853360330) (lf 137453853360330)) (node (lf 2072827) (lf 1153049057485979662) (lf 2072827) (lf 2072827)) (lf 918826693899681832))) (node (node (node (lf 1543626759) (lf 117660831105088) (lf 1543626759) (lf 1543626759)) (node (lf 614467) (lf 7896125290236420390952) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 138005219033100) (lf 15503777959) (lf 15503777959)) (node (lf 3522861) (lf 891820483057057848) (lf 3522861) (lf 3522861))) (node (node (lf 55528894341157) (lf 139648916504672) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679563) (lf 1144009971319865390) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 140754334302278) (lf 1957999) (lf 1957999)) (lf 3228003)) (node (node (lf 11068532865973856059404) (lf 6442975248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400632900) (lf 139646433132596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 140753058463752) (lf 7852433461) (lf 7852433461)) (lf 6442737680)) (node (node (lf 135802505322663) (lf 139646432870430) (lf 135802505322663) (lf 135802505322663)) (node (lf 2089183) (lf 918844280784126024) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1044949469739221014) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 918841537910636588))) (node (node (node (lf 1006739467) (lf 109957605818435) (lf 1006739467) (lf 1006739467)) (node (lf 125357748953282) (lf 819749693805723692) (lf 125357748953282) (lf 125357748953282)) (node (lf 8855486620552901755048) (lf 137999850078246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473729) (lf 17180590136) (lf 3473729) (lf 3473729))) (node (node (lf 100616656707719) (lf 5637390352) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114897932) (lf 918829987132964910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 140754334580840) (lf 140203773485231) (lf 140203773485231)) (lf 3457393)) (node (node (lf 11142328850567594852366) (lf 6443139088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 1135007169977516086) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 5906038796) (lf 69826975260759) (lf 69826975260759)) (lf 107214061027358)) (node (node (lf 516157) (lf 109956800512030) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 9371909871923351961676) (lf 1892547) (lf 1892547)) (node (lf 141304291885296) (lf 1062939679261130788) (lf 141304291885296) (lf 141304291885296)) (lf 900815593925050414))) (node (node (node (lf 9961448974183116652550) (lf 1135019267223158860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 57729259987013) (lf 94564442964012) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722662989) (lf 138005219508342) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293515) (lf 8560226106682844512324) (lf 3293515) (lf 3293515))) (node (node (lf 57727112224777) (lf 94563637493776) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966907023) (lf 1144009971320225838) (lf 14966907023) (lf 14966907023)) (node (lf 132507192107217) (lf 1062939679260966920) (lf 132507192107217) (lf 132507192107217)) (lf 3359103)) (node (node (lf 8781505959783715618958) (lf 1080956277062172702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 761939) (lf 1135007169977778230) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 891790796242731022) (lf 7986913369) (lf 7986913369)) (lf 10939531294)) (node (node (lf 2056363) (lf 1080981565829988382) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 1135024762163822678) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1044931881714122790) (lf 3293449) (lf 3293449)) (lf 112161125400628)))) (node (node (node (node (lf 872488965) (lf 1135007172595253302) (lf 872488965) (lf 872488965)) (node (lf 17114325175) (lf 7527091329569755938856) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 138004682096648) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 1044949474571255888) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 117660831187030) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 9298239971626505338924) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 1130531062973005892) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440987) (lf 9076861061328427384936) (lf 3440987) (lf 3440987))) (node (node (lf 11611234443) (lf 131948911951888) (lf 11611234443) (lf 11611234443)) (node (lf 12396716465226405969936) (lf 139646432968756) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443662547) (lf 1044942872669356040) (lf 16443662547) (lf 16443662547)) (lf 100060054863888)) (node (node (lf 11363716799950966136882) (lf 1080959575597105182) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241820749) (lf 138546787287104) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 96768163627030) (lf 2072701) (lf 2072701)) (lf 92369916264488))) (node (node (node (lf 4765048839) (lf 131952334995520) (lf 4765048839) (lf 4765048839)) (node (lf 1663171) (lf 963862685006069800) (lf 1663171) (lf 1663171)) (node (lf 7584161893) (lf 137999849668630) (lf 7584161893) (lf 7584161893)) (node (lf 3375413) (lf 1098986069003108408) (lf 3375413) (lf 3375413))) (node (node (lf 94569275629730) (lf 1144046257687216240) (lf 94569275629730) (lf 94569275629730)) (node (lf 1663115) (lf 819750796135940142) (lf 1663115) (lf 1663115)) (node (lf 62129856897071) (lf 1130534362313244752) (lf 62129856897071) (lf 62129856897071)) (lf 3178857)) (node (node (lf 130304007577765) (lf 918844280247222288) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879364) (lf 1144031961552699444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 138554908754148) (lf 96766552817676) (lf 138554908754148) (lf 138554908754148)) (lf 131952334995472)) (node (node (lf 135252212596902) (lf 100062001020958) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585320401457348688) (lf 1135017065582329928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887615) (lf 7674593222366639472676) (lf 141304358887615) (lf 141304358887615)) (lf 94568939520044))) (node (node (node (lf 24740152582155) (lf 1135017070347386952) (lf 24740152582155) (lf 24740152582155)) (node (lf 12027736542807803314182) (lf 963864884029063212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 1108015258624950328) (lf 3178821) (lf 3178821))) (node (node (lf 8486285992611741450374) (lf 138546786844688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968260804) (lf 9371864819434403758126) (lf 114362968260804) (lf 114362968260804)) (node (lf 16040911023) (lf 1130538762373087342) (lf 16040911023) (lf 16040911023)) (lf 3424633)) (node (node (lf 97318524477583) (lf 117654187327504) (lf 97318524477583) (lf 97318524477583)) (node (lf 135254830145746) (lf 7896125297933001785398) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310421687) (lf 114355115524108) (lf 140204310421687) (lf 140204310421687)) (lf 10939269150)) (node (node (lf 1007677) (lf 112155823800350) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 9372026965513663807564) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 7674737337554715590692) (lf 3219847) (lf 3219847)) (lf 963865988708352046))) (node (node (node (lf 9346855575561) (lf 1144026468625399884) (lf 9346855575561) (lf 9346855575561)) (node (lf 57730333745223) (lf 900814489917128748) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 138001997414456) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457357) (lf 140750642413636) (lf 3457357) (lf 3457357))) (node (node (lf 10920940896786378424328) (lf 95661001654288) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1071971074081079438) (lf 100059853537332) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192074417) (lf 891803990382395400) (lf 132507192074417) (lf 132507192074417)) (lf 3506559)) (node (node (lf 132503030849705) (lf 94562295316510) (lf 132503030849705) (lf 132503030849705)) (node (lf 778323) (lf 9372080996614564446262) (lf 778323) (lf 778323)) (node (lf 7986683961) (lf 7674584203072756809742) (lf 7986683961) (lf 7986683961)) (lf 131948912074782)) (node (node (lf 8389140541) (lf 138546787385374) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 9372081014206750490710) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 140748628885542) (lf 3326221) (lf 3326221)) (lf 10939531316)))) (node (node (node (node (lf 4630618117) (lf 109964249595968) (lf 4630618117) (lf 4630618117)) (node (lf 1441187619047702584) (lf 92365419708456) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 137999849668620) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 130853695766616) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 1144031964036055126) (lf 417827) (lf 417827)) (node (lf 114362699792580) (lf 95661807009838) (lf 114362699792580) (lf 114362699792580)) (node (lf 130307497500845) (lf 1130538759554515012) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375457) (lf 1153056760375722092) (lf 3375457) (lf 3375457))) (node (node (lf 8633859947400709554314) (lf 100061195714576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579145) (lf 963882476215304244) (lf 132505178579145) (lf 132505178579145)) (node (lf 16309182643) (lf 1044943972181000200) (lf 16309182643) (lf 16309182643)) (lf 112161125400592)) (node (node (lf 65424767508519) (lf 4295393310) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338135) (lf 1135024762163740736) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719085) (lf 108863462883350) (lf 141304224719085) (lf 141304224719085)) (lf 1134999476013858856))) (node (node (node (lf 108862792384647) (lf 138551552344128) (lf 108862792384647) (lf 108862792384647)) (node (lf 55531042086981) (lf 963862685677174824) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807456308923179341512744) (lf 16845045782) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 1044949469739221048) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 92361661333520) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 918829986595995694) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 138004547862616) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3244397)) (node (node (lf 129753983303844) (lf 1144024264971190288) (lf 129753983303844) (lf 129753983303844)) (node (lf 65426915254343) (lf 1135039055815114804) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1062939679260966924) (lf 2023543) (lf 2023543)) (lf 138551552344080)) (node (node (lf 31339772813353) (lf 109955995140126) (lf 31339772813353) (lf 31339772813353)) (node (lf 827427) (lf 963882476215369804) (lf 827427) (lf 827427)) (node (lf 9445881521099734106302) (lf 936845490522816548) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1135001675037114412))) (node (node (node (lf 9887797121270329483274) (lf 112163272949836) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 127008023060679) (lf 1144008871808237612) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 16845766712) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 1108019656671526968) (lf 3162439) (lf 3162439))) (node (node (lf 31338833174565) (lf 900812289282998288) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040730823) (lf 1135002771931168814) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946281) (lf 11811258376) (lf 62129856946281) (lf 62129856946281)) (lf 3219847)) (node (node (lf 131403519221903) (lf 131948912312336) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348821) (lf 100062001266742) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 1062977062656868364) (lf 140204310192311) (lf 140204310192311)) (lf 112161125400606)) (node (node (lf 1007679) (lf 1135019264605519902) (lf 1007679) (lf 1007679)) (node (lf 1876069) (lf 1144031961552699476) (lf 1876069) (lf 1876069)) (node (lf 3375365) (lf 9002947946860493013028) (lf 3375365) (lf 3375365)) (lf 1080959579020197934))) (node (node (node (lf 1225023080250851340) (lf 6443139139) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 57729796874309) (lf 963864884029325356) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 138005084799032) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244369) (lf 140750776631366) (lf 3244369) (lf 3244369))) (node (node (lf 128104984289445) (lf 963865983540641808) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 963870381587218484) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 114361021104136) (lf 141303419347177) (lf 141303419347177)) (lf 131952334995523)) (node (node (lf 131953275027624) (lf 963864884028997662) (lf 131953275027624) (lf 131953275027624)) (node (lf 680011) (lf 1080973869248479296) (lf 680011) (lf 680011)) (node (lf 7047159865) (lf 1153012773601722382) (lf 7047159865) (lf 7047159865)) (lf 139648916504606)) (node (node (lf 1564735) (lf 1144052852273938462) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 9372081028500401651824) (lf 15906676901) (lf 15906676901)) (node (lf 3211543) (lf 107763951239224) (lf 3211543) (lf 3211543)) (lf 138549404860468))))) (node (node (node (node (node (lf 155653) (lf 100060054945846) (lf 155653) (lf 155653)) (node (lf 4228309039) (lf 783718699776720936) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 16844783624) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 130853695766584) (lf 3440927) (lf 3440927))) (node (node (lf 47830836371463) (lf 138546787287107) (lf 47830836371463) (lf 47830836371463)) (node (lf 57730333810761) (lf 963864884700430380) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127639757) (lf 891820486613844036) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359063) (lf 9076861048134287851600) (lf 3359063) (lf 3359063))) (node (node (lf 1400875) (lf 100059182432272) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 109955995140148) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 127550328602632) (lf 132507057660081) (lf 132507057660081)) (lf 94568939094032)) (node (node (lf 7717953587) (lf 95661001654302) (lf 7717953587) (lf 7717953587)) (node (lf 1728715) (lf 112156629106752) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1107963581578018830) (lf 1024123) (lf 1024123)) (lf 92369915904040))) (node (node (node (lf 1543577607) (lf 13086916672) (lf 1543577607) (lf 1543577607)) (node (lf 1597507) (lf 900812290893873192) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 138004279394316) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 140753327489132) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 138549404860512) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 95663954493486) (lf 1663051) (lf 1663051)) (node (lf 9298240007368015970476) (lf 1130533262130511942) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3514795)) (node (node (lf 11068316684945203691532) (lf 112155286831120) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16309215443) (lf 6443139124) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 127550328864776) (lf 8389566549) (lf 8389566549)) (lf 117653515821072)) (node (node (lf 93696104730989123407855654) (lf 6442876958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523603999) (lf 1135039055815114816) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 108857557303318) (lf 2089087) (lf 2089087)) (lf 94568939159596))) (node (node (node (lf 9740205152082650513412) (lf 109956800512067) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125907840344261) (lf 783720897457799212) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789159081) (lf 1130511269750145062) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375425) (lf 127550328864824) (lf 3375425) (lf 3375425))) (node (node (lf 88859811084653856798556166) (lf 4295213072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344237589254090412032012) (lf 1135002771931004974) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735727) (lf 1130533264412213352) (lf 140203907735727) (lf 140203907735727)) (lf 3309935)) (node (node (lf 61026049777679) (lf 1135019264605519888) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151174) (lf 963870381587300406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 114361021104140) (lf 8523800631) (lf 8523800631)) (lf 94568939094046)) (node (node (lf 4362543157) (lf 131948912050206) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 963882476886474828) (lf 1876163) (lf 1876163)) (node (lf 141304291885296) (lf 882795691481956388) (lf 141304291885296) (lf 141304291885296)) (lf 95668450885678))) (node (node (node (lf 17043571204103) (lf 112163273048140) (lf 17043571204103) (lf 17043571204103)) (node (lf 1646665) (lf 918828887084367916) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 138004279984232) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342663) (lf 8560181070686570725444) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 1144006672784883728) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040681671) (lf 9371909855430677545006) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792527921232) (lf 90163711868936) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3473789)) (node (node (lf 8781505959783715651750) (lf 92362466721822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385289) (lf 9298122883533751631926) (lf 5973385289) (lf 5973385289)) (node (lf 1144050110474928310) (lf 747675606019391502) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 117658683621406)) (node (node (lf 2056383) (lf 138546787287070) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 1144046255204073556) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 8707908128071660404772) (lf 3383707) (lf 3383707)) (lf 100066497314868)))) (node (node (node (node (lf 1335435) (lf 963877534855512118) (lf 1335435) (lf 1335435)) (node (lf 8523341871) (lf 92365419610152) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 16845045768) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 936856486444400708) (lf 3178789) (lf 3178789))) (node (node (lf 10551816850382935736334) (lf 117654187327523) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 99135164195684672269221896) (lf 1080958476085887020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057823949) (lf 107758045659163) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539287) (lf 140753326932056) (lf 3539287) (lf 3539287))) (node (node (lf 7181033515) (lf 5637570576) (lf 7181033515) (lf 7181033515)) (node (lf 62127843385361) (lf 6442975284) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419117745) (lf 891820483057057800) (lf 141303419117745) (lf 141303419117745)) (lf 3489947664)) (node (node (lf 64325255864357) (lf 95663149137950) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 117653516222528) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 9076861011850404134926) (lf 2089211) (lf 2089211)) (lf 918841537642201128))) (node (node (node (lf 4764852231) (lf 10939531328) (lf 4764852231) (lf 4764852231)) (node (lf 680003) (lf 8855355982071061905448) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 138000521609230) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 936856480001851448) (lf 3359023) (lf 3359023))) (node (node (lf 88255274378863047984037892) (lf 139646433230915) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 819750793988456494) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574827) (lf 138002668650576) (lf 69826572574827) (lf 69826572574827)) (lf 3309923)) (node (node (lf 11068532865973856010252) (lf 131948912050192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12544200349672429731908) (lf 117654187327540) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727329300533) (lf 1108015258624950280) (lf 68727329300533) (lf 68727329300533)) (lf 10939531280)) (node (node (lf 104465887019174) (lf 100059853537310) (lf 104465887019174) (lf 104465887019174)) (node (lf 12986944728738600517712) (lf 7896125307828606435400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 1108015258624950294) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 94568939421740))) (node (node (node (lf 2885787659) (lf 1080973872671359048) (lf 2885787659) (lf 2885787659)) (node (lf 125358017388738) (lf 94562295382060) (lf 125358017388738) (lf 125358017388738)) (node (lf 1049465172316979368) (lf 1130531060959739942) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506497) (lf 1062977062656868408) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 117653515780112) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323595) (lf 7896125293534955274286) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943791) (lf 1130537662727225452) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 97318524510375) (lf 131948912214032) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653068487) (lf 1144014369366474806) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975162455) (lf 134148203675660) (lf 69826975162455) (lf 69826975162455)) (lf 10939170846)) (node (node (lf 499763) (lf 109957605818398) (lf 499763) (lf 499763)) (node (lf 1892515) (lf 1135019264605683788) (lf 1892515) (lf 1892515)) (node (lf 17249059056) (lf 1098968476816965668) (lf 17249059056) (lf 17249059056)) (lf 918829992434565166))) (node (node (node (lf 11745222795) (lf 1135019264605519939) (lf 11745222795) (lf 11745222795)) (node (lf 40136939708425) (lf 1080958476085624876) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722662957) (lf 17181311003) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342667) (lf 1153035866970128452) (lf 3342667) (lf 3342667))) (node (node (lf 57728185999369) (lf 963864884028997648) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040648847) (lf 9298239972726016966702) (lf 16040648847) (lf 16040648847)) (node (lf 132507192107185) (lf 140748494503944) (lf 132507192107185) (lf 132507192107185)) (lf 3383707)) (node (node (lf 8781505959233624260750) (lf 783720896249823262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761931) (lf 1144014369366736950) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 936826793187524622) (lf 7986913337) (lf 7986913337)) (lf 6442999838)) (node (node (lf 137451705614506) (lf 1135024762163740702) (lf 137451705614506) (lf 137451705614506)) (node (lf 6778560549) (lf 1144031961552781398) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 1107982276497424422) (lf 3326217) (lf 3326217)) (lf 10939433012)))) (node (node (node (node (lf 2483101701) (lf 1144014371850010678) (lf 2483101701) (lf 2483101701)) (node (lf 17114325167) (lf 819747497601056808) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 138005084798984) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 140751448440912) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 1080981569252753494) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 9372026947921477763116) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057627309) (lf 1130533261996294212) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490139) (lf 1153055660595642472) (lf 3490139) (lf 3490139))) (node (node (lf 15772000427) (lf 138546787024912) (lf 15772000427) (lf 15772000427)) (node (lf 14027432137) (lf 109956800512052) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 140750642249736) (lf 16443662515) (lf 16443662515)) (lf 4295254032)) (node (node (lf 11363716799950966136868) (lf 1135002771930857502) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389369941) (lf 139646433132608) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347516) (lf 891803990382395414) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 107213658783784))) (node (node (node (lf 11208351879) (lf 131948912074816) (lf 11208351879) (lf 11208351879)) (node (lf 1728707) (lf 1080956277062533160) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 16845766678) (lf 7584161865) (lf 7584161865)) (node (lf 3391797) (lf 140750642249784) (lf 3391797) (lf 3391797))) (node (node (lf 1026915284316102818) (lf 1144052854756982908) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1679437) (lf 9297978763947629002798) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 1130537660848177232) (lf 69826572574767) (lf 69826572574767)) (lf 3211625)) (node (node (lf 96768634470564) (lf 109956800512016) (lf 96768634470564) (lf 96768634470564)) (node (lf 12544308438262711230532) (lf 131948912312372) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16913441010) (lf 11811340300) (lf 16913441010) (lf 16913441010)) (lf 131948912074768)) (node (node (lf 135252682399910) (lf 1080963973643681822) (lf 135252682399910) (lf 135252682399910)) (node (lf 1585320401457315920) (lf 1144024264971288648) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358756543) (lf 8560036937906308562980) (lf 141304358756543) (lf 141304358756543)) (lf 107213927219244))) (node (node (node (lf 42332338626571) (lf 1144024269602144328) (lf 42332338626571) (lf 42332338626571)) (node (lf 98531217821732469624815622) (lf 94564442865708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 1130538757541249062) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 140753326932024) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 139646432690192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129756332400842) (lf 963865983540953134) (lf 129756332400842) (lf 129756332400842)) (node (lf 17114718383) (lf 1130538762775740532) (lf 17114718383) (lf 17114718383)) (lf 3449251)) (node (node (lf 131403519221927) (lf 1080981565829988368) (lf 131403519221927) (lf 131403519221927)) (node (lf 135254360342726) (lf 918834385984782390) (lf 135254360342726) (lf 135254360342726)) (node (lf 135805995245751) (lf 140751447654412) (lf 135805995245751) (lf 135805995245751)) (lf 4496818206)) (node (node (lf 516147) (lf 963882476215304222) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 117654187327572) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 936838888352776228) (lf 3260675) (lf 3260675)) (lf 963877534318641198))) (node (node (node (lf 44531361898509) (lf 117653516222531) (lf 44531361898509) (lf 44531361898509)) (node (lf 48933166964745) (lf 918828887621337132) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 16845045816) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539277) (lf 9076861041537218084932) (lf 3539277) (lf 3539277))) (node (node (lf 97318121824421) (lf 95661806960656) (lf 97318121824421) (lf 97318121824421)) (node (lf 1071978771065159822) (lf 900819985864507444) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419363537) (lf 1044926379994693640) (lf 141303419363537) (lf 141303419363537)) (lf 3539327)) (node (node (lf 132503030833321) (lf 900814488306286622) (lf 132503030833321) (lf 132503030833321)) (node (lf 778315) (lf 918844280247222336) (lf 778315) (lf 778315)) (node (lf 7852597337) (lf 1153011674090078222) (lf 7852597337) (lf 7852597337)) (lf 138549404860446)) (node (node (lf 4094074925) (lf 139646433230878) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 1135039055815114848) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 1153035864956862502) (lf 3162383) (lf 3162383)) (lf 6442999860)))) (node (node (node (node (lf 4630814725) (lf 112161125400640) (lf 4630814725) (lf 4630814725)) (node (lf 1441187619047702584) (lf 1134999473396121640) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 16845766668) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 134152230699096) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 1144031966183538774) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747652) (lf 900815587817979950) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127393965) (lf 140754334285892) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408225) (lf 1153055660998295662) (lf 3408225) (lf 3408225))) (node (node (lf 1417261) (lf 963870381587218448) (lf 1417261) (lf 1417261)) (node (lf 131955422757064) (lf 112156629106740) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 140750776483848) (lf 2007157) (lf 2007157)) (lf 112155286855696)) (node (node (lf 65424767508503) (lf 109955995041822) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 1144031961552699456) (lf 8523620447) (lf 8523620447)) (node (lf 1153060609606975724) (lf 114361021104150) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1135014319756378152))) (node (node (node (lf 40134926016521) (lf 139648916504640) (lf 40134926016521) (lf 40134926016521)) (node (lf 46734412128261) (lf 1080956277062631464) (lf 46734412128261) (lf 46734412128261)) (node (lf 132506789404873) (lf 138005219033110) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522871) (lf 1062963868517138488) (lf 3522871) (lf 3522871))) (node (node (lf 30239724216359) (lf 94560953024528) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 95663149285422) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182190) (lf 138004682096728) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3162479)) (node (node (lf 129754184655012) (lf 112155823800336) (lf 129754184655012) (lf 129754184655012)) (node (lf 48934106488855) (lf 1144046255204073524) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800691) (lf 96768163627020) (lf 8523800691) (lf 8523800691)) (lf 139648916504592)) (node (node (lf 3825655861) (lf 112155286831134) (lf 3825655861) (lf 3825655861)) (node (lf 106994141370981130044981282) (lf 112156629172300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099733975230) (lf 96768029818916) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1144008874291871788))) (node (node (node (lf 9887797121270128132100) (lf 963882476215304227) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 118210990497927) (lf 819749694476828716) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 138001864065092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 140753863868472) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 918826688060915728) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382927) (lf 1144009971320127534) (lf 14027382927) (lf 14027382927)) (node (lf 62129856946257) (lf 96766552817672) (lf 62129856946257) (lf 62129856946257)) (lf 3375485)) (node (node (lf 96218744414351) (lf 138546787385360) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973401685) (lf 1080963973643927606) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365782) (lf 1099008059235991564) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 112163272884254)) (node (node (lf 417835) (lf 1144026463994478622) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 131948912312404) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 9076734923155465437220) (lf 3416479) (lf 3416479)) (lf 1135002774548742190))) (node (node (node (lf 1225023080250851336) (lf 13087014996) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 44535120437257) (lf 94564443127852) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 138005219033144) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375445) (lf 9076861042636729712710) (lf 3375445) (lf 3375445))) (node (node (lf 96768366002340) (lf 95663954444304) (lf 96768366002340) (lf 96768366002340)) (node (lf 53331750395977) (lf 100062001020980) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 11811880968) (lf 132507057856721) (lf 132507057856721)) (lf 10938990608)) (node (node (lf 131953275011240) (lf 94564442800158) (lf 131953275011240) (lf 131953275011240)) (node (lf 104576584825608356753915930) (lf 1135017065582231616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862825560) (lf 96766553161742) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 139646432993310)) (node (node (lf 4362592311) (lf 774711498374479912) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 16844423176) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 114361021104184) (lf 3277079) (lf 3277079)) (lf 138546787147828))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918834390481076278) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228309023) (lf 783718700582027304) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 138001863180296) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 134152230699064) (lf 3473695) (lf 3473695))) (node (node (lf 47832447049751) (lf 139648916504660) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933703852041) (lf 8855401020266358947884) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639725) (lf 1130512371275055172) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408215) (lf 1153051260938453072) (lf 3408215) (lf 3408215))) (node (node (lf 3154485291) (lf 4295393296) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418129) (lf 112155286831156) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314385) (lf 129749620293640) (lf 141303419314385) (lf 141303419314385)) (lf 107213926793232)) (node (node (lf 16308953267) (lf 819750793317302302) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 1080976068271767616) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 140747018272782) (lf 1040507) (lf 1040507)) (lf 819747502097350696))) (node (node (node (lf 2617319431) (lf 117658683621440) (lf 2617319431) (lf 2617319431)) (node (lf 565315) (lf 8855337967672552390696) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 138004547862540) (lf 16577781959) (lf 16577781959)) (node (lf 3440941) (lf 140753864360052) (lf 3440941) (lf 3440941))) (node (node (lf 29140078370853) (lf 138546787385411) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181279307) (lf 1080959575597154350) (lf 7181279307) (lf 7181279307)) (node (lf 9298226494919463764140) (lf 1130534361642156102) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539297)) (node (node (lf 11068532865973856059428) (lf 5637668880) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 133055269986498) (lf 131948912214068) (lf 133055269986498) (lf 133055269986498)) (node (lf 8389566517) (lf 17180590088) (lf 8389566517) (lf 8389566517)) (lf 117658683621392)) (node (node (lf 93696104730989123407855638) (lf 131948911951902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 1144046255204073536) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529086) (lf 1044943972181000214) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 819749701120606252))) (node (node (node (lf 9740205152083120300038) (lf 109964249694280) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1026932878649893058) (lf 7895990184446622285868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1080992019110461640) (lf 1130512369261789222) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408193) (lf 134148203937848) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120682653817520134) (lf 109955994861584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827885064449117683724) (lf 1144009971319963694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194287) (lf 1130537662458789992) (lf 16175194287) (lf 16175194287)) (lf 3375473)) (node (node (lf 11142112669538808283150) (lf 1144026463994478608) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366625961301253300994070) (lf 100062001102902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 11811880972) (lf 7986798679) (lf 7986798679)) (lf 107213926793246)) (node (node (lf 3825639465) (lf 138546787123230) (lf 3825639465) (lf 3825639465)) (node (lf 1876131) (lf 8855401037858544992332) (lf 1876131) (lf 1876131)) (node (lf 141304291885296) (lf 936838887815708708) (lf 141304291885296) (lf 141304291885296)) (lf 95662008434734))) (node (node (node (lf 25840603766799) (lf 1080976071694614604) (lf 25840603766799) (lf 25840603766799)) (node (lf 44535120453701) (lf 94563637657644) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 138004548419692) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457353) (lf 1153030369411907652) (lf 3457353) (lf 3457353))) (node (node (lf 31338833158153) (lf 94561490010128) (lf 31338833158153) (lf 31338833158153)) (node (lf 13624729743) (lf 1080959575597514798) (lf 13624729743) (lf 13624729743)) (node (lf 132507192107241) (lf 936838887815544840) (lf 132507192107241) (lf 132507192107241)) (lf 3506557)) (node (node (lf 8781442908838841073806) (lf 92363272028190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510288969) (lf 9371909859828724056118) (lf 6510288969) (lf 6510288969)) (node (lf 9372058511608756486326) (lf 96766552883214) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 117653516083230)) (node (node (lf 1466539) (lf 139646433132574) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 1144052852273938516) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9076861023945032040484) (lf 3178761) (lf 3178761)) (lf 10939269172)))) (node (node (node (node (lf 1597579) (lf 100066497658934) (lf 1597579) (lf 1597579)) (node (lf 8523341855) (lf 1134999473396023336) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 138004279394312) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 936857585956028486) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399830) (lf 117658683703382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485861384) (lf 1135001672419639340) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057823917) (lf 107760394633284) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359067) (lf 1108019656671527000) (lf 3359067) (lf 3359067))) (node (node (lf 90068884478223274941366282) (lf 117653515960336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 131948912050228) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 936856480001851400) (lf 7986913395) (lf 7986913395)) (lf 10939170832)) (node (node (lf 11363464596172608782372) (lf 963865983540641822) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6510321741) (lf 6443139136) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 1153055654555844622) (lf 2056435) (lf 2056435)) (lf 963862690173468712))) (node (node (node (lf 2617434119) (lf 6442999872) (lf 2617434119) (lf 2617434119)) (node (lf 1614019) (lf 9298077839840896450600) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1130511268139532302) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 107758045659192) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414891845003001860) (lf 139651063988320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 7379517380278345973806) (lf 13758980235) (lf 13758980235)) (node (lf 62129856929839) (lf 1130531063778312272) (lf 62129856929839) (lf 62129856929839)) (lf 3342691)) (node (node (lf 130304007577771) (lf 138546787123216) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308438262711230546) (lf 1080981565829988404) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 140753326931976) (lf 68727329169461) (lf 68727329169461)) (lf 6442999824)) (node (node (lf 1107989974220161190) (lf 918834384642424862) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12986944728738600517712) (lf 918844281589432392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 792724804888477732) (lf 141304358953199) (lf 141304358953199)) (lf 94563637682220))) (node (node (node (lf 11476787339) (lf 1080973874818842696) (lf 11476787339) (lf 11476787339)) (node (lf 1630279) (lf 918828887084269612) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 1130533259983028262) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522881) (lf 1099005860212703288) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 6442696720) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 918829987938271278) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 140754334613612) (lf 17114718439) (lf 17114718439)) (lf 3539313)) (node (node (lf 97318524510351) (lf 138546787287056) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108007568553951430) (lf 900819987475267638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 17180327948) (lf 69826975031351) (lf 69826975031351)) (lf 4496719902)) (node (node (lf 499755) (lf 1080973869248479262) (lf 499755) (lf 499755)) (node (lf 1990891) (lf 1144026463994642508) (lf 1990891) (lf 1990891)) (node (lf 17249042672) (lf 140748494667812) (lf 17249042672) (lf 17249042672)) (lf 918841538044854318))) (node (node (node (lf 11745222791) (lf 1135019269370642508) (lf 11745222791) (lf 11745222791)) (node (lf 48933703852103) (lf 1135001672419377196) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930637) (lf 17181925552) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391821) (lf 1044942872669519940) (lf 3391821) (lf 3391821))) (node (node (lf 10920724715757726105608) (lf 94564442800144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1071978771065159878) (lf 9372026949020989390894) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419363561) (lf 96768163627016) (lf 141303419363561) (lf 141303419363561)) (lf 3408255)) (node (node (lf 97318524526761) (lf 94561490010142) (lf 97318524526761) (lf 97318524526761)) (node (lf 1007709) (lf 9298239977124063477814) (lf 1007709) (lf 1007709)) (node (lf 7986815065) (lf 78071231332366) (lf 7986815065) (lf 7986815065)) (lf 13087014942)) (node (node (lf 4362575925) (lf 1144031961552699422) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 9298239994716249522262) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 140749300875302) (lf 3195149) (lf 3195149)) (lf 5637693492)))) (node (node (node (node (lf 4630585349) (lf 1144021519950659638) (lf 4630585349) (lf 4630585349)) (node (lf 139650796011694) (lf 92364614402088) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563847118569510) (lf 138005219033096) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227943) (lf 127555160834136) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 9372080991117006307372) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590605) (lf 1130534361507938372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539291) (lf 9076870070726705397868) (lf 3539291) (lf 3539291))) (node (node (lf 11745452171) (lf 139646432870416) (lf 11745452171) (lf 11745452171)) (node (lf 16174948557) (lf 109957605818420) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 936857579513495560) (lf 16577880275) (lf 16577880275)) (lf 10939269136)) (node (node (lf 1499191) (lf 1144009971319816222) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 117654187327552) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 936839987327189014) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1080956280485314600))) (node (node (node (lf 13355835527) (lf 138549404860480) (lf 13355835527) (lf 13355835527)) (node (lf 1613893) (lf 1134999473396285480) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 16844783638) (lf 7584161833) (lf 7584161833)) (node (lf 3424565) (lf 140750776483896) (lf 3424565) (lf 3424565))) (node (node (lf 125355601207458) (lf 1144052852273938499) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535388921925) (lf 9371765740242601426990) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324271) (lf 140754334384208) (lf 69826438324271) (lf 69826438324271)) (lf 3309929)) (node (node (lf 1062946280693907620) (lf 109957605818384) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 138546787385396) (lf 1761367) (lf 1761367)) (node (lf 16443654372) (lf 96768029392908) (lf 16443654372) (lf 16443654372)) (lf 138549404860432)) (node (node (lf 1107989974220161190) (lf 1135007169977434142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401323098192) (lf 1080973869248675912) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310388927) (lf 1153012775078117412) (lf 140204310388927) (lf 140204310388927)) (lf 1080958476085461027))) (node (node (node (lf 42334217707533) (lf 112161125466188) (lf 42334217707533) (lf 42334217707533)) (node (lf 12027736550504384708614) (lf 1080958476085526572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 109412288176133265261412394) (lf 140754334040102) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227973) (lf 1099009158747635768) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 92362466721808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756131049668) (lf 95663954755630) (lf 129756131049668) (lf 129756131049668)) (node (lf 9372026984762366017710) (lf 140754334679156) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539321)) (node (node (lf 105015240155279) (lf 1135024762163740688) (lf 105015240155279) (lf 105015240155279)) (node (lf 135254830145734) (lf 8855355989767643299894) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204310323415) (lf 129749620555788) (lf 140204310323415) (lf 140204310323415)) (lf 13086752798)) (node (node (lf 516139) (lf 112156629106718) (lf 516139) (lf 516139)) (node (lf 1990819) (lf 1080981565829988436) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443)) (lf 95668451147822))) (node (node (node (lf 44531361898505) (lf 117660831105108) (lf 44531361898505) (lf 44531361898505)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 138004279394360) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178833) (lf 936857580050448454) (lf 3178833) (lf 3178833))) (node (node (lf 128104447402149) (lf 918829986595848208) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978771065127054) (lf 918834384642424884) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419363505) (lf 140748628738056) (lf 141303419363505) (lf 141303419363505)) (lf 117660831105059)) (node (node (lf 97318457409704) (lf 918828887084204062) (lf 97318457409704) (lf 97318457409704)) (node (lf 1007711) (lf 109956800512064) (lf 1007711) (lf 1007711)) (node (lf 7852597305) (lf 747675607227482126) (lf 7852597305) (lf 7852597305)) (lf 138546787147806)) (node (node (lf 8389107765) (lf 1135039055815114782) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 1144046255204073568) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 9076861025044543668262) (lf 3244303) (lf 3244303)) (lf 13087014964)))) (node (node (node (node (lf 9592613182895642705925) (lf 112155286855744) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 175926223028284) (lf 1144006672785080360) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 138001863180300) (lf 15638257831) (lf 15638257831)) (node (lf 3457321) (lf 17181311064) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 131952334995552) (lf 1368227) (lf 1368227)) (node (lf 127556839325892) (lf 918829986595897390) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298240007368016167116) (lf 1130517868967493702) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440993)) (node (node (lf 24741897609229) (lf 100062001020944) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1080976068271767604) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 114355115524104) (lf 7852679221) (lf 7852679221)) (lf 112163272884240)) (node (node (lf 30239992635415) (lf 112155286732830) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338079) (lf 131948912312384) (lf 6510338079) (lf 6510338079)) (node (lf 140754468946164) (lf 135251742343190) (lf 140754468946164) (lf 140754468946164)) (lf 1144006675268616232))) (node (node (node (lf 9740061023700435124228) (lf 139646432993344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97926681115943860034904130) (lf 1134999473396383784) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789404841) (lf 140754334023716) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 1071971067906097208) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 95660598870032) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162573) (lf 963865983540789294) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 138005084799064) (lf 16175194347) (lf 16175194347)) (lf 3211631)) (node (node (lf 1433647) (lf 963882476215304208) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 1144052852273938484) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896983) (lf 91263223513100) (lf 7986896983) (lf 7986896983)) (lf 139646432993296)) (node (node (lf 35737953558569) (lf 5637668894) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 1080976068271833164) (lf 1892581) (lf 1892581)) (node (lf 9445881521099197104318) (lf 1044931881579905060) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 95661001654307))) (node (node (node (lf 9887797121270329483268) (lf 963882483530252364) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15503909063) (lf 819749696624312364) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 138001998282822) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 140753998102584) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 92364614205456) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845521) (lf 963865984212058158) (lf 16040845521) (lf 16040845521)) (node (lf 62129722695761) (lf 91262015422472) (lf 62129722695761) (lf 62129722695761)) (lf 3391869)) (node (node (lf 105015105872015) (lf 139646433230864) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510288983) (lf 1144014369366638646) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 1108015258624950284) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 10939432990)) (node (node (lf 94905178124558540946620442) (lf 117653516222494) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258181) (lf 138546787385428) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 1153035864822644772) (lf 3449251) (lf 3449251)) (lf 1135002771931029550))) (node (node (node (lf 1225023080250834952) (lf 131948912214051) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 57730333745221) (lf 1080958476085788716) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 17180327963) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391829) (lf 1044949469739286608) (lf 3391829) (lf 3391829))) (node (node (lf 127554691580068) (lf 1080959575597105168) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843418185) (lf 1080963973643681844) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 127555160834056) (lf 132507057856689) (lf 132507057856689)) (lf 4496539664)) (node (node (lf 1466419) (lf 1080958476085461022) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1144024264971190336) (lf 1827027) (lf 1827027)) (node (lf 1693418338862825528) (lf 936845489046421518) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 139651063988254)) (node (node (lf 4362592303) (lf 774711499179786280) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 137998238859272) (lf 16443547813) (lf 16443547813)) (node (lf 3326231) (lf 11811881016) (lf 3326231) (lf 3326231)) (lf 139648916504628))))))
set_option maxRecDepth 524288 in
private def p24767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d5402245fd87e63d5a1abc34b0715001606a8db3004e37547a28dc7004e01140028d91004e066419e80890bfa1b0c1ab46619e123d0432d40d581aa374c6ea8f391eba37446c88017004a01142f486db0caa3d3a06ac09f083600a479c80d5032e36447af8045000a375419e80890bfa1b0c33086ea9ebf00a42f686430cca1bae6dd8f431bb21af62068f0682371bac35e404f829e04bc027811a84a700a420841ab8a2a07b20d4c1a9035607b2128cdd704a609427adcdb301c2371a7acc6db0d520ef27a5c09f01a9094e129841d01b237547ae8dd1002e3d2c6d980271eb211241f88f5b1bb53d2e1298dd5083a3d2a7aec41d05260fcc2264f4b813e03640698dbb02a635cc0118f4b07e60fc46e88ddb002e3d6e1f48efb00813d2e7a58dde9eb317dc6dd425384a6371a786c65d1e1117de2848dde84a7374c014822901b203846d98dbb013e107c0698f4302a604fc6ec8d73081a094c32d865f0db21b442f385f700d6000c0204049812e009c023c4131e190006023800100913d5e14984469e9b089c00b82428a6314442cd853084a3375c1288f4d1b66371c6ea8027008e3d562f586990c36009c2b985791bbe37746ed851107e23d4c0cc8d909ea7025c20e80c7081e376427785af088e09642ae4f4d9e9a371a77dcefb0ca93d4600b83e89e9f005c1f48ddb07e215927a6cdd50af2377c6ed83f11b763d2e20f80f90a1211227a4c097082a031a7a3c6e10d3a0eba781c09703323c0c0234f458bda190c3328f0884a3374c0148dd5008e17b4321866504a23642208c22908220cec12a425184520cf41284f4382aa3bb279bcf3700893d0636c8f3f8bce011279ec6990c353cee1e784d687d3089c1f4832904853ce607c8dba9e6f17b432186651e0d3cd611482509e67157c26583d886af08a4330825086ab0d541bf83569e6314441fe83d89d5708bc7554f2f804a022400280449e5b005c0224f2b802a004c69c41b58d3217aa0d9c1b303c206d230bc6170da217da794c09701c20314793cf0100893c9636185fc9e470e9c12c834e9db300e476c4f218756130c2dc4edf842a3b7a52cc1f303de07c452c453984020e7c6ce453585560bc2254c539078614d2252c4a90782129278fc585072e015c6cb847b02561b94314c6cd0c513c76293852b172518ae328862a9e37041c0a54f19880202e271fc211035938ee71d8e3f09b638f278bc6d90cb63c1a056c0950032048c0564f158b1a162c2e445658a2214da2b0c5610792159206bc09f0852035a31dc6d50c753c4e1a8855c9e23028408980109e1f16bc26b4ef980523be2786c19b018d3c2e00483d89e131054783c22904a53a3e06c817a9cb705642d984d69c93396c2bb85751c91396e72d857b1d1d3c1604f842507b13c0e0638f018c26179a77fceff122a14944864eff8a4e14ac4a74efd8086183e3078efb8db617a277cc22904a6010c77bc65b0dd71b642f3467d8dd61bb433e4ef586561b8c340c6d50d013bce1ec858f0a2e0e2a778c41908911b7e0ff821a8bbb1b7c2ee869d07613bbe37186d38b02177e2ef86d29da3089c1204dab8db2196a508c19b142136a604a80ac8b2b16142ca4da78b0a07dc2ca45138b1e144a6d2c22707be09ec12045138a260e2a6d1c111009e01c26d0c30500f536761b683b09b3716341d4855b0b7935c60ff8d709b2f07e423d85989adb07cc1c8839b1ad70ecc1b6c21f05971a8c352864c858f0b1c1b682ca86930d2476886048b43162c2cf85a10a220fdc1ec45d38bd2174600385d30ba135a61d985ab1acf088c34d4d65842a17020a8c02502a200a401080271b2a366c0118d6b02a63bb46d38da10af636920a8c079004a009c011802102a236746cb8d6d1dda36ac6d1857b1b51054601280270046359401280230042359c6b48eed05ba05426b4cd67004a008c01081531ad203240a8850b052a113a6b3c0250052008c6b34eed813e107c07c80d282bb013c0ae80709dcb061c0f64d7183e6087a2e0c58d0b81092620082488cb31a6432c4d6585ba35926b7c6db0c1d35a604f842b01aa03e40a8cd711ad215ec6b7414d82a205340f64d6d9ada054c6cb46019dca1802775c4ab02d1179630085e51dd31a6c1d94d679b360b746b34ee7813e035a772c6ed0d353b8e08881689dc33b4c1d94edf8b1a0eac26a85be8d771b4435d4edd8b16168276dc6db0ca93b6621580d49daf1aec36886569dab1a6c342c6ed0d09189637086249da73a9c34e468b8d4a1a2a768c5df0d1116ee2c685ba9d9f195436d86b49d9b149c0fb85969d9710dc0538dbe8d971b2c2704ec98c6e1b5437146338dd61bb4319445182220592227c44f077e1142365c6eb0dda1b1a2f0c5e10d953b1e11186dc9d8b06dc761c1e702d93b0605080a303d93afe08881389d7b162c24e85a29d7707f47564eb99d5e086a75bc6470c6b1b8431a4eb5846608d41c54eb386ba0c8419746c98d921392758c585038a149c10d85951d5f3a9c3234aaf83fe07f45574ead8302069a755c3fd0495184e36c86129d531bd4327c21b0bc7178c327462f8d9a18ba316c6ed0c591b263648ea78dc21b7a752c08b0402087c0488ea38c8a3a8637686009d3f1bcc304c6a50c11088e37686ea84431bac37686448397088c0e58220876f022c1cf8201011d0ed61db83690769) (q (ReplayFast.packedGroup 6 0x107473e8f2b1d0a0a5c7894f2b802601e477c4f138a16113a123c3f5048d0ab6156845c91bb0b6403c82bd11b901666968013008a00fc13e826d00e63a1402c8e7c9e0334b401380231bee1b0c6c64eed848e0a042fa46ad827e1ab26c8c2871d1517d61f98e74818b05140218f01018917be73a8d2d05023a2a02cc2dd1b1900de74b8d2d1abe00dc7a380591bce0fd406c8e23048f3a2c1328d2d04ea0a1c73e8e85083a3c4a02ccd2d01ce394a020cd2d04ea3a2a01bcd2d00263cac73e80371b1a008c03980410bd2179c2f785f51e8e34b4039804b004601646f380dd1bee388c01c8d911dd9016620e8d2d002603641fa80b5023a016415a82471cea0af474282950896142c71142478526091a01bcd2d006e3d047494037806e036469680e51bee388c0a980d38856034a795cd2d1e5636347a28f479d2603b47294f459a5a3d0671186c31e7337dc799c0e11ca53cae00980731e553cc62068029002601e47948f069e57008c7954e9b8a123a6a795c6bd1e533bdc0204f21857a28826e9cdd31bed3c7e1fa80b49bb310646ec4f19880202da789c50b08953c2620080b49e070cf47454efb874e3c9a773c3a7069d3b3e729857b1d1505860b084251dcd1ae60b086b88dc31b8436a46a980621aa21dcc01b057a0ee233cc3b10cef188434e43b9862619e433b8edb1b560ee2766c11907b13b161bf838505e9369615d8da49d770aac1684e5b89ee05ea6efc02f08b5374e6d58dd28dab006c36a4ddd898e0bca6edc19901a9376627784468da31b446dc4dd78cf6195a6dfc3f91b750abe15780509b5f08447624d9783ce06da376c2bd1da10ee61dc8ed08dc33b3c36dc3df087503566e980d51bad1b5615e8da48c2f0dfc1c282f080d70514035861701891b466df80e31b5d1b360aa86b9884a034a358c4211e651abe2148f128d5b009c79446ab81c23c0a120c22704811a960198f2a8d4707e478f43bb805e0eea34cc22f1e611a5e0198f4e8d2b13dc72d46938b0a365a046c08b011902460458090815f0254057423f844e08fa348c1b91d75023e045808e8183025c060425584520952062c0970189030e04b80c28b4f161c2d345ad8b0e16b22d4c5870b5119462c28ecc8b2f16142cb42578452095a2ccc5850b3116ae2c385aa8c7b194431e460b8ca2182a320c6a50c811a0e35286a28c871a94341410f8c86043a2ecc6430bb117ce32185f28bdb190c2f645d58d3217522ebc6990bad198e34c86628be31a642f846738d9a19ca333c6cd0ccd187e366861e8bf31b342fc44178daa105a31bc6d50c6d1886370862083bf1b840ef466f8dc219ba22bc6ed08ad19a637686688c731bb431c45db8da2176a33dc6d10cf517be36d85ee88af1ae422b44178d62105a1dec6af07791a3e35683bc8cdb1aac1de437d8d2e0df2335c69306f919a6347837c8c831a541be46218d220df2154c66d0551176e33482a88bab19ac15441df8c82077a087c621021d007e2ed801e800f175400345d78bae001a2ecc5d9000d1af601686bc9baf00cc7a4425384ea094a1f3c09d1e3102b61f380ac9bab16347904dd380663c220aec03502b916e62c685b88b7b16342de45bf8b1a16fa069c09f01a5034604f80d08173027405c40b7813a02da05ac09d01690936117824c88bb164422e459f8b16167a2cec58b0b39098e11882628313028c0c44327846a0c9a059c09d0165168e2c585a2848f08bc123463f875618fa027c0a1009d1b0e01a86c29b37084c6cd4249845e09226e8c1e703c606ba22dc0e308b5371e15782d48483006c02b82409b770aac16a4db3870a0d626c8c13f00d535ce1958d698d3a19fe370867e8d5308a435440059baa371c2bd80048487089c12140c7812e031a22dc09708123d02027c45b009d34e603980428a630fdc2984ce7880e3c1a36cc06d00211aa619e82548d130d141be86890daa1a4a32dc32d1e8e19fa31fc4d51ac90d5e77d8044869b0d341ab461d8c3a0ef432186ae85d70bac1c545fd88a617de25d83bd0d7e1b6c35440058cb6339c6eb863f000a37541408dd11eba17f42fb80fc8d830e746b4465b99ce375431f8dd7000a0a046e88f391eb90bde155838a85e70bcc1c082f68beb1b642fa46558da21b0231fcdd3000a375413a8ce68bd70eac75a40218dda18fc0ef40059bae001432d8039006e35cc67380211b66371c0708d91033236ec69c8413081e37746ec84f31baa17f46e88017008a17a42f586db0d32195430d83e91bb6377c1f885111ea517f620e85fc9a73038469c8f028cb7196c0024f2b867a3d122ffc6430bfd0ee61dc8f068cb7339c6e38dd30042364432d8dd5067a3d147958db29e8b08a47a24f2b99ce00d46b98d3980e634e232dcdd31b22339c0108dd5067a3cd432d86d90bce3cac0204f4581c210547a28f4f83323d22002c00519cd3b6604f8ed8882300cc208424b845e092a7a2c0d504a93c361c28381069d094632a86db00663c32002cdd7000a09421ddc3bb07723d060cc80c69e7b04fc25d4411882203540234f2785560bd2023c097008d00160028d391e7a3d6a375c45308f90016002802700461bac6d94005800a37747a08db31e563644209809703463c9c0634f419a723cf603986eb9b7635cc361c1531dd9035679e8662800b03546d980051ba63cac6e38dd5004e) (ReplayFast.packedGroup 6 0xe061c2838106a5073e048812d8c020ec2094c12d039e04a27afc1731ebd3d961118ea1041e3d0404884ab00c20be26d9c3a71b660be27b1c3171e4d3d861ce839f13913d7e06481669df307c477c416b874e098417c416782d6078c0b34f5d89220b427adc0c903653d4e2628f5295eb07140e08af49eaf12a47134dd1819237440b24da1838a36821bec5e306f93d56217857c9ea708542df4f4f844216a27a4c5270a562eca068c42901a13d1e1c886509e8b041c3514eed9dda1b8a7a1c4b51e83083c1d285aa9e7f071c78b4f3b9c06166c7034f3983ea029c0e381949e6f0acc02846ab87ee1aac2514f3387923cea798c3970b313cae28b83269e5314640c446b98b021ae42d44eeb80c23baa318c631029538966e18e251e430fec05a46318c1218c2764cec903213c5e05381271e2707740c84f07871a0d8c1d64f0387fe0fec2d14415873a1052780c363065d3be6083812a8d270e5c3494ef789523972776c681065d123e2eb868e8907123c24183d89ba70e846e94ecf840616a274dc30709c13a660fb852f0b2d19f6190835d0a860cbc33e85a89d2f12d42d54e939d8e165215bc6690d020adc1954e8b87f2092a742ceb90b2d39f629d81b29ceb0e9422d4e5b9d5e1662729c18119c307dc67085968c0b18ec3024e239eb219726fbc5450b521ae42bf4de7844616aa6edcea70b2d374e2a185a89b5b10dc2724da18a5616026cac4b50d9536462928527162936362498edc9adf1b9c34183ac8d971b2c2d54d5f86be0ed269cc20f0b523a7c0484d2d8a2614da679c68b0ca13386764819299bf1bbc753865091bb0e5429285968ddb3b1c2cb46b98bbe1bc2345cec708b517be340832a89e3153c2d4445b841210562a285a887831a2c37943bb87fe02d2173c6e50ce60b220b0c53b0361031606481628183015c03380911b4217e4303406b80d60304019803119bd03060358cf3005e3382035c025004e00a46ca4043804e09d420a80451dee095201bc0c500d634b401b8015002e379c73a83f5049500de01b804305da39f469682e31d0a09c406040c584ca030403580c51a5a00546f380fb1c450306711806b00861b0c6fb8161018200dc69682ed0cc239f20b0c037008634b401483ba818f00d40b040af815e0112062c043006e0bb41738d2d018a379c00a8037008601646fb802701823cfc73e80c705cf010c01b8d2d05da39f413b8e93006e1064696827107820b9a062c043006e34b4062826505da39f413b82711d263a1420c83f509e2112a062c037008603141ddc2ed1cf90b661ab83e8818f00dc02180591ba5031601b804300b237dc6d680c11bb6394a060c043006e34b406c8f3900b300d435c4043818a394c0638d2d1b1a008c02c8e75002e17bc02185e70c2617a46b782d91bee00dc6d6819908b60eec0608e93027e388c27986ec8d570f3c29b45ef9d1600dc6968d8d1c4601dc74284f9018e016473a801705b237dc01180450bce184c7298dad0d4a116c1dd8e7d1d260a5435540c780b217ba062c2d91bee3ccc69640599abe016474980c51d563a642ba8e8a818b0b646fb8d2d00b23a4c2048d8d01ca099406285e70c26008c0638e5305b237dc0cc8dac80b33634696807300260b646fb80231d16237473e841504ea34e479480589a730fcc12548dd87e60a4c12548db8c8a087a376c17b02f203ec08e8da91bcd1aae01b831d05b60ad473e82511da117d6200824a878313c474240599a5a008c149826500b10bae1ff80b685b3388c01b8d2d05b20bac2798f4685d700dc0aa842501b2034417583c109ae0eac1098e5b0b790bae6968f4701b23bc401b42d9806e10946c68ecf1d263d0c07c84f3007239f46d682e705b2179c6d58e7d1a5a36340118f031e690b9e696826504da17d422542d99a5a03146af4241879e0f0429b40c58026008c69c40af82a2000201bc03700d73b3c74940599e0e39f201bc0371c45012e17382ea808306340574037806e3a5c6968f011abe016407c8df7081e03140208d8d009601cc03540419a5a010473e82dd1b223a12062ce9700b203e46fb840f1a5a357c0098f01006e0b6474280c51b1a0b74120440d87da3b42062c40f002601cc06242d99d2e016407c8df7081e394c6968d5f1e0201e43558dac80b300dc6af8d2d00b23a142068e8b050e0b641f98e971e6239f420e8e9b089502be1f580ae85b33a146af8d2d1cea0b6413e8f2080b30164745424784da3c1a02ccd2d1dda34b46af80131e0200dc02c8e7507e63d04201841d04833cdc73e40599a5a357c0098f01006e0d5c1238de707da10342858d2d1abe004c780803707d2016474c85e907e235bc2258da9083a090446e8e7c881b091c6f386ed081a3a12376c2651a5a357c0098f01006e3a5c03c80430bd23b6c3768f2b1ce91bb61f686ec881b09941238de71a5a357c0098f01006e3a5c14b82951cea39f41f6840d11ba3c5c3068653048236a2123cd2d1abe004c01b824711b6100c20e8e7d1e023cdc69648db87ea236c742850b0896236c74282471a5a357c0098f01006e3a5c14a8e7d081a3cda46ece97081a34b46af8013006e3be246dc8db1cea34b46af803705f6237246dc24707ea357c01b8e971a5a3c4c7a08e8500f2236c795c2931cfa10347954f418a160a5c2254f13848e357c01b8d2d0806))) (q (ReplayFast.packedGroup 6 0x18f631e86d69edb10a42b14e039d5216aa6edcddb0c05375e050809f02c933ee36c8cfa9a8b380c6dc81231a8512861fd84a089a7133426983d899f7059c7b680cd0021068610483a51f32068404743119bae0c4266eccfb19ba01cc03b8d44a0df0f041a2506d83e2087a823c3a7208d052605d8148a0d721844328010a0cf1ba483385e30c722d1a834c0ff0f25419e36e86e90446178c2788639172d40de678903682c3088c0b050658a760d62260c66f0cfe0b141bd832a897f0aac18b82f5097e1302318c0670c623efa831c4910b4541861118f98a03b111480e46398406087a0a1c205044618e40a18020881b0aec206505f886a139282ec4270abd416e214855e8ba7174c022503797f240dc4f94cf581d237aa678c20b041a27d2671ccf119c603a467a44c1862e0bd426083d909020ff416850458832411282cc2c906f60cba1a4c3a30691415e088816f026d410e0339043174541566808def01ba370a829c20d206a25a2212c42509ad41466f481451c09413e1d585bf0b7a13247dd504d883e112214ac29505f1412e2558f409fdf150c057445d890611741ec4e9f855641026bfc20f074a3fbc7a04d33841e3a7a66eccdd1a6601e46bf50499806316c0768c6499f7337466d807519f5411e15582f8a08b106c2e04da39b4604e2821c545015d410612c902b874e0bba67bd02b19ed3f3e1d38fcea027404c6a745bb88923bc420d85baa07f106c2af500d8956403281ec3a3041e13c40438feea077082c81a5039841a374a6dbcdf319ee039c6db45ad8a7616b274fc11102c6114403084ab1d3e3dea81bd03517e9386e70d8e1709b6386281ac4b51f7e3a7e74f8f40a067117c272503197ee10d45dc4b4f96d210d45a7502f874e084c2ad90249fcb084c7f2502d8c2e0d42815cced01be34aa814c1f30b2d409e2ad85c0a04b130c2e04ff99ff22852318c4b50c61408e1bc85a8a04319140e5501f8a7602ba7fdc4ab1ff5050e0a185a6a0332dac2a29018a03b0c64151501b80ce27ca80ccf9913e5405e29d84ab0b5940567ef8fbea02701cc68545f585560b5c7d885f49fdb3be40f886251fd940461838bc49ecf046422e430186023d9a7e7cfcf06a1403e2398daca01b14ec2e0500b84b20a6a804c6031fc1401e1d18ea4a00b0434257814aa00716342c58bf89fcb130c7f250018b863b7a7ffc3ab1ec53ff62488edc9ff701847b14ff99cea25a27fbca0700ce25a27fac25905e53f9e7f38a5e9fe709741aa4ff1898a0c5c7e64fef9d3e023a0b0c1611f313fb6323821e9dd73d047758f7a9fd70b04716419f81163a84316819f00413fa61d38f629fcf39d44be4fbf874a3efa7f2c3ab0b7d077610c8ea3011d03ce01e843901e5050e0ee814303493f8e10580908db301bc36c4fe180ce082c7da4ed78276140c09a447d9dae11f27e6c3ab05563f341774fdf9d46087a7eec4451fb705cc2464fd983fe08044c84fd783ce3b327eac5e10c953f4e0fe821e91471ecc3da83d8913f227c45183d89fa316647d7cfaf0dd11176158845c833f051c0cf808c9f7715647dd4fcf870a0bba7a5c1651e9605a27e6c58d1aca0e2c21385170696158a7e5c2150b1a15642a98ecd9d823b340f64fc9840207f44d94fc383fe3f0a7e3c6471d4e3e127a5c0351e953f16082813a9f8707f45594ee3842a3b8a7e0c39710c13efe03380909f7b12ac2e044d189a20f627ddc55307b13ee608a82ac9f6f07f475c4fb5874602427d9c20101213ec618a8dba8d4707cc34986a30dd2075c7d7c5e3043d3eb672e85751c953eae04383a3011d1b2623783070d923cc62378f30829312ac0a44fa9840227d27d3c13d027604440bd4fa5897e13041ec4fa384b20a627d0c3a705e93de608881368183082c0604d95841a36526fbc2091bed0ee613383b88d83161c360424384d6090a780c4091ef102b600c80ac9d2f0e3478046e184f61b826dfc20d1d2d16261558dbe88af162422b410f8132043a2edc22b0bb50aa611582a88bab08ac2ea4f99874a3e62278c20909e1103600e840c9d330e5474c4f5185023d42758c1f31d61392672485690ae215bc7234f9f87fa09327cec58b0b46125c242838b064a0f627cdc223074a3e6429d83529e270e3c18183b2824b3c4c0924f99841e16a27cbc0c91c7d13c61d084f09f2b07c410c4f93874a3a84111808f033a16a27c8c39d076136fe6df82d29f1f173c76f43498692023a7c6c1bf03953e2e03080909f130ec47c3cd670b51031610880c49f0b07cc46e4f83860e01ea06bc03501ad3e0624e8edc9eff17940484f0b862e36ea12ac215098a16ea121c01707be101c02285e90bce3b6c6d5824306ba095229ac3150a690b3e0058f0a85230a441674ee19dc21662167c2cf04910a5614a82f489ff13fc1f784a29efb04cc790465387ea142c07d844a848f00a43298dab048d3bf677e8da89ef70e940484f7987ba039421d4f779d460872069c03901a51a9613a86a480870cf40214d39898e0592057c3a51a7100fe2f4803e8027004c057425580520952782c4591e0902b60568611036a02ba7bac39f039d3dce100821c891b03240804481890212341ec4f71846a08c41a84f6f843a18ec3244f6d822e05a27b5c39d082a359c1d84f6987360e745ce43c987920efc29b4415841210527b3c03d00fd) (q (ReplayFast.packedGroup 6 0xeec790859c80bb017459c90a50186042402e8aeb0186069402e8b39214a2fdc0e5864b0bc2191c753866f03de27d40338ea506ea0da43288bf91f023b745e7845f060e0b0c27282371c86361c217903105ba0a7a061c1a500ba2ce48528bf70396191c75386451d4207bc548852917f2167c76e83f713ea030c5b68fab17da0f3e1d38537079e128c28940c3834a017459c90a517ee07bc0e586471d4e2a442948bf90b3e1474061863501922d3c0bf8e3e8a5311c434540c380ba2ce485281791c15017606c81a500ba42fc29480c3217642744d240c381b2069402e80c3038a2a9481d89a48a5342fc29480c9217e369c52a81f1214d369e85f81ef21464272294c0c3038a14a2061c1c516690176061810900b9181659a8b6903de42ac2a2864504463e644f8410982de382a02ec05d01863e0476e860508be04225a7c1ef032504260e5864b0bc2191475082030c4e18dc4c890131ef5030e7058605039619141118ea100ba05e406189a51ef63d047cc8061095614ec2a2909115f9030e76e859f07ee147406181ef0396191c31a864504060424573c1810325042611181091d4226cc7bd8f411f320184255853b1b66096412f8447169e3942040c081091d04266e98b611cea27a2061c1ef04063b740e586450446167c1fb80c92146374c4f48f5b0aaa14da029c10900a604aa02ec60501861b5c0b79061039619141118ae70c8e3a9c0b7805d1f0a19441b48dbf15ad2b9e0b7862681871b5c30281cb0c8e3a9c0618b371f0a2c92061c60515ce072c32282230406030c7f38da72031030e30280c302f1369e2388eb095cf05e40e586471d4e19141118b3517ea19441b4845b01862da2450c0611d251876322906c8c2b0e9c7cd45a7826a02940c74477a026361a209c1ef03e22952061c0c90186382c0b78a592146269410180c91be6072c32282230826191c7538e0b02de31fc0cb813f0b0e27cc3b6897d08e2169a061c0c91be6065c1018587166a2fd40f7821d0c8a191c1118413027e030c30a8ea70c6a228404b8c7f1c1605bc54684770b4f369c2968521024e042c30e447788ee119c5738f588827103c20985a68c3b025c30e80c295cf0614290908d0041050e11185872046050a31bd035096a3a6c4eb462784062cd457389f103de4052311c1ef043d17c60f9859880bb40dc57440198032047415a805d0be2064c30883eb1b5118160d286230c4e05cc302859f168e2e8c2a290931c51189e5a390bf161a060456086050b3e3b747fe851d08be124c5c28a6b03ea015c083812b0c4e18dc0c94605968e2e8c2a290bf161a2e842938e5f1cba409c28886049de7109c7794623834a188c10880c902e62e8c4e190711f2e3dec0f3860902ca1bcc8254cf18a761602311cac119e22e8c58690db1dba3ff422f8493170a29ac02b81f5020e188a86dcac119e22c345d18ba103ee149c4e18fbf0c063a9c2ca859708be0e5c86ccf0b1709188e09586231d423efc4e150d78642435611c832aa10b041c0fa81de8d630e5c328468b8a4e165231dc49502710696345859f1dba0fdc5d18b0d106220b45cf89c3041e40ec560908502de42ec5a390bf030215140578f9900c21bc431d81a51c5202ec28886b102cd42165cf8b0d0a3a29ac0fa9085168e42fc0c085451f321bbc31a8192a10b40ec5608f97030e14da749c3a7210a3e82294ca55134a14a4552468b97462c345cf8ba1138640ec1d28ac11d2642ec5a3868b21a73a645c74e93973e270c5d08b0d03ee29ac23890d3168e149c7498e74a1a72e845cf8a6b08e2270c81d8ac1161a07dc06485270b2a1b7475082231ef63e647a090a180c24282830c9a520c22a92093c62503be062c0934529820e14a283bd00716c13a8e7519076a1a30b8c6dd469183721a42867c3fb093d3f160528fc4a19b00340048070a19712cc21884e2a19315241ae8580a18f121c24c8fbaa18b14ac5ef50c387560f647dd84cf0b81062628d8188a18306e483b44d18a8a134285fd0bf161a070457e50bf838a06f45a350bd830e06ba85dc16f0192084469950b98302064285bc9f31f562faa701c2031c0542d611c828a9dd73a841118eeaa1672d545b48f3116d542c65b58e9916b542be0f790aa8beb17d409d50ad8a760d52855c203038a0872854c6450446374a853c9a521462ce284fcea104463dec7a08061213d41c60309070a14b07145d150a384060e94752821f00c219141118f991e82428629d84ab1b5d427e255816ca13b07144e1509b88be14742d150278a22157a318c213204d14a610586308a3f15c427243bd8a3e14a41de5099883a0f6284bc4911e1542561ae8da0a12714441e4855ea12303246d7508f8c8a3e52846c1210321422e0b281e71f2d02de1fa80b69edf06a431f4ee389aa3b8a348cf6f0d213bae1078eea9f57081c7d54605877e14ca0d3c0870746069c302808ea1130fc42995087a10e2bf40e18b46a10f06ec0df8b0ca0c32ce481d8b34a037406c57444d1a0c21912265c4cb09a1421617c82590639420e0f8812a89470aac2514d359a7a066469a424b85563ec412582d6a1030e94107808ea0ff083c7c94f7b841e3dea7e6c4d51f9941f62638f62a0f7096c1505079822e0aba83bc1fd043141d60908594a05b0e9c8165073895601840b35071898e059a36bc5cb1c15) (ReplayFast.packedGroup 6 0xe6c1a242c39b06340c0398d4a82c30bfc82f412f84063aa46e9412787aa0f1429b40d784063ea2019cec70b310066019801901ae084c2518215025d035e06b8127210e00640198160824f035c00c858d00663b7c1d5817b0b7a0b0c0ae8e0b1b02071c09340d78066006450d8a0d01ae28540dc81619dbe04be0bd8e0a81af283450d81ef12d2366c51d83a31dbe3fdc75240d5819a06ca063cf2903d900ce01980c7217e382a063c0191dbe00cc70580c71b02035c09340c7806600641d582130b7e16f40cb80d90b1a0b8c1768e151c22031c06a815d1bdd031e1378e1e806700cc00c80c71dbe167c76e83f7003216340bc812f0a6e14540f68213217e167c00c83ab0b72144c1748476818f00cc2cf8edd07ee1592019c0191dbe0584019404f8a4e3bda019c04f01b200641d585b90b7a084c85f8d871cbe031c17182ed1be6390c71b80330696394407d8dcf1a1600541388660869715bc725430d88be36ea027c04f1dbe0062167c3ff0a6506360c690c5166d063629383ce809f013c0b0d01b024e149c77b80d7a13a07140338ac0809f00640278d87217e366c2a980d701f642246ba8d8f031a2cdc58689a5165a07cc80340d78b2a013e00c858d07560d2c75a84c905c616dc8668179009e03e407d80d7217e390c6a780791a15035e00c8fbb02c20fbc09d404f80320d2c264842102f2013c6cd855101ae169c0d3404f80320d2c26482e30b6e05e429d858d078642fc79485291c86353c0f6830d00f2013c16743c3803216341d58eb5219a3eec05880ff02bb05740d4434b80320eac2df8213217e396406b8df3081e05e408e80d90b1a16ec07d841b1b9e342c01380150786158c19b90891cba0fac6d4860d1b56095c71b834b00950f0e00a841b078614442238e5d04ca0fac022860f1b5116ee00c83ab0b7e084c85f80d702f239442dd85511f5a169c29945bb80320eac2df8213217e394472c80d702f214ec294830d09b6395409980fe8b2b36246c5857b1b0d069e86681a707b10c362ca830c8b4f02c407f459d83de3a922cac9f1010e2fa2294cb4713662dac0f990768947421c50a8a0d0372286a186cb69173e2fd40f98b9f166a07f434842cf9a56348c26f8d2e858737bc70580d901b6038c6e18e2107ea16ea0d3c2cf001e01c20b0c1e70359049e4d280671549043e0538db88187060402ec207034d01360f981b91d323abc36f401980ba006459c8a4117ee27d45d181ef0402070c10c864b0bc201340618f81179e0c1c76e845f1b59030e59c81c303de086432386350c4a2a442cf8edd0a3a117c78b404d803227d45d1820100ba290459c81c303de08643238ea717f23a645f0401980ba030c00c8b35141a01347c08b1d060e3b7422f8b0d039236b47ea81ca809b26941078b37161a07cc10f86471d4e237459240198186017400c858b1f02167c76e851d08be121c24c810f024e080c0f7821f0c8e192c31a85e102c20b0c18681c315ce3b7422f804d16a90c3602e80c300323e0476e845f021e049c10181ef043e19142cf851d0b16121c24c82c304463fe2161c20303de087c3238635022208440f68ec102fe061c18690a3019e0f641618794861b07bc4b482c38386064a0b0c05d018600647c08edd08be043c093820303de087c32282231d42044424c84870b1627c47bd8f991e82018429d84ab0c0a08446d781ed019e061c44f41279dba117c7c08a1b173e270c5c2820f074a0c1c36584ab02c22d1c093903d172e3a841118f7b1f32018429d81a482c33b7422f89c31f022e14183882d1062044424c84870b1608440f6818707b2033c84f81278d8e36b2087c529024e165410181ef043e192c2f08637159e01361838dac8033017406185870b3a128c186820303de087c32286471d42088c31a8ea7021e0064859868b13e60b0c85b401983de044485881810372169c0c78c7f1a9e342c0528021009a01cc00c8d8701ba054c6db410f840607bc10f864504463a8408e86270d9228fc5e689f303860c1c7bd8f4100c612b4108813f04463d047cc8ea11ef60e94047808b0b0e0584721817f063a0084132810f0cca1af471b825917d60cfc72546c9840607bc10f86471d4e1a2e74c8f311779189e10181ef043e191c753868b1d3222a4452862713e51a2e4f0887d10f2189e85186d9019a189a186c4a3106220b450d8ba11386434c0fb820f074a1b747508223011e3dec7cc8f4100c214ec255868b20ce2d1c6d981a304c23b6412c8627063a2de41868df48d1720b44188daf019a189c5c284370d91189e83c801089472e7c5fa820303de087c3238ea7094516760bd8529024e16540e186d68b2b270c81d8ac08a53189c5cf42c39f323dec7a0853b00c212ac0d2c3811d25049e8298a06821308347df40c38212080c0618b3514aa41b43228223024e2cdc2cf8edd034a374c59641278406295483686471d4e07c42388599072a2c92061c05d021205f410181ef043e191411181270b3e3b740618dc30a52029c6e982c28a53374c0d28a3a824f07bc101821f0c8e3a9c0be85870a52049c54788dd14f9049e0938a3f014e02cc6e141279d4e31b42388e250b2a049c08f8d488a532fd4251ce9917b904260848b0c879f149459242c3950a06961fb83ce8213017450d817d173e29ac0538e2508be11c476e8ba08187)))) (q (q (ReplayFast.packedGroup 6 0x8c484c44118a0a10422b0c59107120e0c64d8c8704623bca1abc3571e9903ee2bd8c0c806315c48098cc0804f00c401380fb18ee163c2c58561059e31ea2b0c57518e9157e1608ed0804f00c4013855f0ac1159e2c5858d199614342e3456181f615cc65c455f8ae2009a250cc5109ee315a208c5910b16104221fc423081a4052216c2731819104609984a080d70b6c6094027806203ec0f481e5035a03642c7858d00d6009c82e8c16804f08c42c88389070602740138c4d1866315401284271de610341ff8c4518a60d44625842d0bd1009e0138427199230f46ef861b036a10441448cc086a30a0c7964027804e08c42c8858f0b1a027420683d907fe0d442af843f0acd157e2bb8cd4887f163c1c1858d070e157c1a9435186a2324c6638017008a17a465c842d9db63d421a8c351192610761408cb886a30a241418c9080d700c407d81e903ca06b406c8351081a406c035858f0b1a10742af8c16883b10fc216841c887f163c2c6855f187910b60cc842d0d2e377c651442d8b1e163430c861b1e4a06d47978045066e005c2b38c9a883b163c2c6855f18a90d4601880fb01b2100c1a88c4d180230cc6238277085a10742f3442d84ee004c60d441d9b561aa46254351806203ec06c83510842332460b8c3d195209dc6ef861b036a10460098c2a86a300c407d81e903ca06b42168383070e0d442c68560808f0a246504043997209dc606403183d207940d680d907060e1c04e810107ea40640218403087e106420e83590062305c63e8c55187a32a43528cc0806301ac0f281e9035a316c62f81eb03ca05942c68031186631440ce834308222d9c25a8b628063011c30d8663006230d2208cab10a862ada021c09d03d207940d6810107ea40642c8858f081a010c1ec433b902e150c4064043846207a40f281ad01b20cec6028c43186e31d4639804318e10cee1c1838704620d642088c33188e312c62a833b033a2032208c23120360e0c1c38359204230f461d841118714086118858d0332205c4068543182e32a464d8cc10087005c021501ba0363034650826d1921406e80d8c0704ea321a80dc2690502302280cc5910b1e0e0c2c6841b0ace3dc67b883d8a02b0b6c64550138ade15ec63e50078ae215bc63a4ff998b615c4635440d8b22163c04e822f08020f62204c4070812311a188c40d05760c4212bc30308de3b82018c0310686095a7f1c20307223f8a7fbc363071a3e427f5c4b50d81347618780671a393f9e100839f1ad536de0fc84711dc134761cf83911efd345668a8fe71a3933b66db80e101b633b27f3ce67050239ea68acd151a4e09b47394d1584d209d468a47858f0e1e240dc87849e9f080c1d08f4f0c71250e1cf83b31ace3e6249ccfe712720bf44a14fe786160c145d84e25873a3892499c309061e24ca7f1c1f31f22351c34e86a71d4e178c814856d04393bbe77790289cb707cc2388e5b20d93f562708fbf8bc21a827d7c1c51f5912161da82cb215504be0f781c5025d0ab624282ac9f5b15946af4fa9841e374a7c4c39b06be0ec2776ce990a5e3bb272cce5905e53d9e1068d46848700a412144cd899a3d9a092c1f502493d961d28f648cfb0e8433e4f3f83ea3cfa770c3911dc13e1e1ad89d29bcf0e746f383b084f7344413d8d249eef07e42cb4857871e0e3442b4f17935a13c44e44ec794e23dac52e440f881e3dea758c39d073e0e6c4f745bb80ce16ea754c39d073e235274dc0671fc50bd61c1838905e90f0e1d3835086ff0dfc1e14e798c020eca737c42b07b1397e100906c9cb33e841314e17871e0e345144cfd9c2e33f40768dfe88bb0f6408a845c9cab370c6e44e3d873a35aa714c41516a137266888dc91a4938967c383b29bcf379c34d4e21873a3b3a70cc39d040607c46b54e11873a080c6b54df58aca0ed26f8c2030d8137be1c1838905dd370e6e18e6f04da39e26f5cdc31a2237261358d189b8709dc1418e629b7b0e3c1c68b809b6b0e3c1c68aca9b5337fc67e80e71b7918e60f986389b4f0fec2534d8b83fe41b26c3c38f071a24f26c1c30b060a0d8c5d54d7587220e345c94d4f84061982321c6430c99277e1af836313bd216e1c7838d10b5352e1af836317b5351e1ce8f889a6b027404f80fe99d302746744d2f9f56209a695c97b13da11ec4ea4d238402087a681c30516e933fe33f832a99df3fac71e4ce9813e03f2671c2130aa642f2300c601011d04b61cf812d011d31fe63f8cef19d2037c0758ce299df31fc07680e319c533a667280e51b6131fe63f8ce901b6039c6714ce99be203746824c7f9b9236d40708ce898db31b46f48deb01da33ba636cc6d19fe038c67c4c6d81ca03847004bf786be0d8c5c64bf59a6a350a5e6c391071e276a573c1f103e61eea51fc391205128567d58918940f0e441c78b888da7072c3698648930f3abc0e5479586c60d9c49a46df86be1b5e1b189488d93125478546918392072a345c36313c919860f98faf205118de21c85828b4f08040ff85a68c4f3e140f98eb8824738646a381231b79183e1cf82011efd18361b188ca8c0b3ddc04845bb84163dd22d3c1fd130d16561b3836316ed159635385e30395158e1b188ea8a530e441c7838d1781128e1008091081f3a8481043cf86c6274a0e7c39f0402073a1e1c38505f10d2e34183b485d3) (q (ReplayFast.packedGroup 6 0x94c076843b0d66184c00d8c9907fe090c2b080491889006e1ee804300360b3c6144253804e0bac63d4251806e025c05a80fb035e3b6c2bb8c711ea231d20d7c40509b6114c1ee8043004e1ad435f843b1e0203b40d78c4281f703ec60241af9e7a034a07bcf01188102d604b802d190e302420284db07ba010c63980ed0db61ad476d801b1841025e0168097194a104462f409781ea025c05a8411197615d41678ccc816b08c42c883890706027463383fb1de63fe201bc02d193e03d465782cf006d01662c8858b1b4d00de65a8575195900b601b8047005a02d402c8027016502d60998c6080b3047405a8037005a016465783df008632c407b8cb308a6136c61182c108fa006a07bc02d006e016465781af049e009c1c4838307d231240728c0a80b300dc1278def005a00dc127805909de32da02cc59108320e241c1858d09ae0bc40ad8c60805b02d401b8047049e009c2c883890b1e0e0c2c6809d065200b41fa841907b23c7c07b825109ae0bc402c815b18ce07942c682bb10e634cc3ae425189e613bc63740f78b22162c273849e805b03dc05a802d048f0af460e40f7816a00b415d82bd006e011c0998c26805b0ca405a8037008e00b407b8c65041233141f28043048e31341288c2481ef00b401b8047049e010c07b8299176103de194802d01ee091c01b8047041206bc26f8c4f01ca304207bc037008e00b4104824f0086319c14e84df176100b60168329035e00dc127802707120e0c1f48c25183603945fe402d89b20ca405a81af006e093c021802707120e0c129802d07d203dc6628c4d07ca0946128801a81ef0e0c1c48027049e00dc19483e9016a1b5476d86b5016a0f7c203804301ed00b626c802d004e13dc6328c2d00b231040728c0284a70ca42748037008e04cc637402d805a01d41dc42098b22162c86740b5806e011c12785910b16082464983f5016a094c64a40b58412324c01b8c8b049e16441c483830b1a02d426c84dd192e317420c84d702b60bc205ac0b50653093c01b8dee816b117c1048c9307ea00dc6458047004e16440f5858f013a10641ec80b5183e04e415f84f310d1082601b8c8b008e010c1048c2f0652197c33d8c5d0266325426f8c1f08030afc03a8312826716442c583fb0266129a104c1af006e093c0138c0701ca311402c8dee835f06bc1048c1e865300b46734209835e08246498027006e322c023824f18ba3df464a82bf09be28b464e84f71bdd08260d78037008e16442c583f504123254194849e87d301641784209835e00dc02380270b22163c2c5809d07ea0ca41048c9b08360f643ce878d08de1e62104c027006e06bc6458047049e08241a7c2bf183d0ca61278c9d09de37ba104c53b070616341c3834f1462150c51541af804e00dc023824f008606bc6118209053a28841608cb11efa3182104c02705d632d42c5820919620b04194420987ea16442c58209093d0ca651785251451006e00d855e841313ec65b41af835e0aec15e820884a7127c2738dee8413009c6138f7d183906be01b8047004e28a40138037008e162c51783950b1a28c43c680431442093c2c8858f070607940f48387013a0a641fa83d9083e106c0d7834f1426149451582090cf900de16783e90802094c01b824f0086009c64982cf198e0ca414f8a22880300dc2008c9304a6093c14f80430b160b3c6638f4906522c52200c253049e163c1c1858d070e15d42b782cf182a335407286af18a50fa61f482530af631ea1f4c57504a50a4627c824681ef03dc21d42538c36318c2868cc2849306bc0708a10848f16442c68155084903de60c80e518ad025e662841118c900de01b8097059e318c2b58c68812f0fd401b85910b1e0e0c2c6809d18d6106c7b8855c806f0fd401384110a16112420d82cf012e333465d856b006d025e1fa82cf01ee009c2858ef10892106c1248403209a08a42298247193232446228c9b07c6025c129850f1c45091e285858b0b1a091c2e38cc2848f0fd428580270892100c1238290809303840244247848e3d42148c58b0b1a171466b42498086009c64b8cbd19a6005c129865d1db60fa41758cd081ef0fd401385e7059e3054224841b181a15ac60b404384ca03dc0218249203509de023838908220b5a023c38905a5010e0218265004e113c0138389008e3c2416984fd05ad011e0f58389092a0b5428581388087011c07b8c0f194609d4021404781ee0a4413b8046852310b460440f7883a03dc07a82650802324c12486a505221412352c0f518c9141601383891efa0b52148c40101ea03dc64980271e1207ac14885670271100607b82891922401c1c18231013a16441c4840108533bcc660441d813a03dc6038401070608c42c883891de6305c07a8c0f0ae2301207bc0f704fe0a0c60640f781ea107460740f5813a0fd4282403189ea32aa013c0310852009c07a80f7013a090c1ff8c6518b615dc6344429804e03d462f440d802e3692121c5910b1e08c47374031804e03d4601802701ea03dc6328027048610342148031004e03d462d42438486009c07a8c69059f163c2c582ce84871a9406c824310191aa62c7858d0d5120362bb8c748d5310a42ae46a58aea324234bc5c71995198e57a8b41037a2c1230dccc30c33162c2c685c48bd3141c65545e78a0e3062282c5910b1e) (ReplayFast.packedGroup 6 0x100c118822f078a1d0418583d1853221521e2c0f5078a1bcc30483d10ef21cec08484c70fc10f461e286f30c121bbc75380f5072216640fc87470e0e042426387a2878b0e7407a84ab1e8216ac10684c70e9500ce0198f40867707fc10f42df9faa0ed2139c33b0a8a152444e40f588460b7c75a81270846109416f82730956011c1e8842707be0f1424f82fb03d6006c2e58ccf085604ec07a442b907637c445c4429873a0e7c3bf442784e60bec18a885310aa0e443608203103510962c6842305be3ad2211c4ab008e0a6c3ac881b109e0804211869b024e1d641cf8f13108608cc11782d2853708c4117829a8847088c7508127008e08c4119822f073e02447a0806105e20eac14d8854883b07cc7984419837207bc7518faa88230e440f98fe6881b0e440f98538881324e41818932880f19cc35044038b1a17aa1c4c2150711100603082fb0c1d0fd6165821c87d3170c7f243e58382072a1efc391071e21ba1dcc59f0a06168a189c52b1d65049e1ef812707be0ee42e188af10621fdc1ef827304060c4a093c1270b3d0f7e3fb88a910620ee41ef83e1046608bc1cb8865092a0b5a1f0c1c50a4e07cc3288ce10dd2075432743df8f6a20c4454876f040241b43238ea71d3221f21dcc3b90e610f760e281ca877300642e782f5075609ca1c4c4c502d10d3e2498f7886533abc7b94313874e0eac44988af03de42a485542f58b9a0062167c181037a152402e429183e63a1213bc1f71d723a62139c58b1d6909c673682c11aa909be1068de684db080c6a34269861e08c411783b30d421784272842f053d099e18783b284a7070c0e54251860a35aa124c3050765091e29d80fa846b359c1d641af898e1b0410687c8826708cc1178f5c81eb03d4434847b0f7103d623784710f55011e023822f046203d407b81af045e08c407a813301ed06be2838d1481ef370c13a82890502399207ac04701ee08d428380f5035d08d611782311a2908261d4838a81eb08c411780f501c709a41398d12808f011c07141af846208bc6e44133878a0f2c132844681ef0f141e5826501ee08bc1188deb088e349207bc3c50796099411880f704d209fc2238d1a81f708c411a8ee681ef08bc13283c5079634441188d0d04e6111c68940f59a1a039613f8d1a81c708c411780e31a2234641338d1e81c708c411780e304e209f473140e3846208bc734826d1ced02d61cf82071cf1011e0238231045e02d4686826f1a1d02d613c82691a2d011e1408046812f026404d81de80d7082c68e405986be21da024c701060a1d72023c231045e0a1c13a8e60808700a400a8efc806f0f8421d403183f211c41c88598805b00b451e8435144900b621b8439176d009e640857b1995006e00d80271e31006e013801b05f600b401880d3007201240168027006e03d400d82fb008e010c62e82bb209201aa018c05918ba006c01b8043006200b407a805918ca137c2068edb0d6a03da02cc037005a03d4018801b00860164649801707ca0aec76886570cf6025c2c5858d0626136434b4097805a03d4018801b00f2309202cc0370062006c02c8c4501ca0d3c01680f500360bec0238043004e01aa02cc01b006e137c0188043081a3b6c35a8f0100b203b46214059808600c401b801b09be103476d86b51e020aec17d8047004e28b436d8405094100de00d803700b2325415e8c2680b300dc00d82fb008e04cc123801b05f6011c05a4037805a03d400d82fb054600b407a803100360bec0238043004e0e245108037026633140728c4f01a610ac01c86cd02a6396201bc02d01ea00c404e8c6518ce03941fd8243188100b600d82fb008e00b401b8059194900de0168c87006e328c00d82fb00620a740238043004e0aec51080ed18e500de018802d190e005c00d82fb008e010c2c8858f013a0fd401b8ca507ca0aec76886570d76025c08e80e1194e10641ec829b1085038626e86ea812f009c78f4037805a03d400d82fb008e082427d8caa806300c40168036806300b40188c0880b304cc62f40318062016404b40b58266317202cc23100360bec023858f013a0b3c05a85750ade333466a820900b2109c24140b5846216441c48383013a32ec65f83fb0ad210a204bc03100360bec0238cc502663192024c6cd02a60bd2018c031046216442c7809d181e304c21183d907fe012460a406b85462882024c575181900c600d8043004e13746078c07080a300c5fe86e10daa195c33d803117fe0124600815301a501260718c0480631374200401b805a006c0188c0f006f03d46044031803600dc0168031194600b46398ca10092106c2b98ca8809300b40248c7307ea025c01385910b1e162c04e83d900d61e742f4879908de0c543c6406b813a163c2c883f507b200b464380e118be311c13b86c31862308416080730e3d012602180270092194c62f404998e607940f4841b083e32a41248c46806300c400d80f50ace00da018c0f518ca006e016801b0062321c21f8c968063006c01b8031005a01ac639857b194100c600d8037005a012465380b5005a329c2178043004e31cc076829f0062289a05ac017005a010c2c8858d09b2317c1488c47081231cc2b88ca908421ab426b4049803600dc16d8c790af632f200dc037016a101404b84db01f606bc76d8251012e0f740168043013a))) (q (q (ReplayFast.packedGroup 6 0x84410990cd19ba0f1c1eb85370b3e168c28085cc8da341446be44ed83de13b2366c20b0ea51b0e10181ff0fc5134e04f80a109a51afe1878fea8d7b1f5c81a88aa8d6b1f1438b88330ea640d441e46b3873e1cdc39981f30822095c17d8f270e351abe0f7847c8d5b0e7c2478259053a21c2352c2fb1e4e1a5e182830f10cd1a061ad812c8cfb3e2441341c383861e1233dc1c503821f92339cdd30ec919c60dc865f83e63edc2cb465d872a14941ae8eee8cb30e44194c1f3038a0ca432846539da63e22327c39f0c3518a67bd90731e81186e1b183ca8c270e441d8461183de07c43d24601873a16aa2f5c30f1ad917a61c886608bcf07fc6ce419b842a066a2e3c11f0041066e04f80a11a7106662e38199033636620ccc1a3033237a22e3ce090332367a2e2c1f908e20c2477045a186ce3daa2c8c5270fd515ee2d584dd0765159e04f809d1a7a336c06e8d368abf157c3fd852b1105158604e8da88abf149c29287ec8abb1b9437486290bc6420c0eb821a8a7b204c3d386a3100d14d60dc81ca8a0b0cfc3e944fd8402080c3bd403d807a33da0ddc1bb0386200a27ccd2f10050d3e0b8834e89e7162c76044ed874a0ab2275c7a50a4e1eea274c55b0c7d139e033840e89a708440b644cb88fe3b7225fc55708010166108811102d207b40c38058894313142e0449f81c63432247c3a704b214d2242c087037a15241038eac8907127409c4481858a0dec19642ad84023f7c74d411982320ab2215c921136a12045b78b4915fe07bc5b4842b08fa2d5a240cb4904022da40f98391082210e423e82fb08be36ec5ab447d871e0c147f3445d86ca08e41c9833488b30e6c1e5443f8aae1544024443b873e3a6a21cc1f31fa110ae5ae842d08562982216c2ab093a3af47d88eab05ad10ae1c681f106c614e44da4429873a0e342ee8e98884f09641e1440386b60c841d781639ad20cba02cc11102c63afc02c813480db04440368f3688030ea42dc43fb899e13240244131826207b21f6c41b0a3201220ccc19d033237b20cdcd9f0336364a1efc0190e590f662108edd08b203ea1eac1f31a450f2e1c683b087330e7c30083ae8017002c22e43838016431a1a1c00b21850b460058cfa8583002c26942bf8016132a14dc00b097d09ce0058fa484d7002c827426980161b62123c00b1d99090e0058fd68467002c7dd423180163f2a0f4c00b090507960058f9c835b002c240412780163c4207dc00b0b41012600583d88023002c008404187220e74024402786420e5477640159e2a0054640802701f633642b98cc2802b0054013c02719850056093809f035a32ac1218c81003630fc60c80e7002a0fc41f98cd7193a010430886591ea2330a0d6c24f024e163c1c181e50b1a07a41c386af0361049e0f281e9035903ee2c7858d207d01c61878d6a80b3002c1fd8f04808f011c02c8d530576354202cc2bf058239a2023ce811aae0af4738400b8806049c02c800b008e0d8c423400b80e2091c07d82d1015e018400540fb80b203ea112c1ef090901c602c807101f7011c3ac407185a201c4057806101f6002c1af812680170b4409383df08523b3c3798683001608c41da82fb05e503ee168812707be10a476786f30d0601644248367076a0c2c394407187960f542ae805907be0b44093800b046208cc139807110920d9c394830b076a1a6c7b28ea11ef60424030826b21221e440e4856480e3150c168405985a2002c118805906320bcc03080711fde01c4005823300b20c6482083df05a2080c0938399044a0d7c6a340718462002c02c831905e60184119904100e20f7c16887690f220724207405980b203ec18a829a844b049c1c6876281f7216c0934059824e0f7c168842905360bec1d9869b0446388429d80fb024e01641ef82d10406049c214829b05f60ecc34d8ea1044638841cc8091076e37c420585cd04ca08c41128e7b0d7a0d0c32e86f7112e0c5429e84ad10be1ca47ac846b04d10e6616885430ed10be60f78d9c812b02541f6801d091d0b4616883df0efe0804093888b071a0be444e835b07321a9c2f1821f03de200217cc12707be002c1188233074e410420082f8884b150c76744238d0219c21efc75708062104412820f024e0e34005823106c63dd46a380610a76150c6d9882a87a30c3c6fa4399801608c411983b1076a0e6417d82ee878b0c3c1da429d844642b4767427183de3dca135c3a70fa908d61ce8dbe845f0c3c0d7c20d1fd504ce1ce824881eb08d420a40db87223dda007c6d1001e036c67a405986c60162038c231045e111414e40498bba1662007cde901be3802005c127001609ac09984ab10b637c4360820f0ead002e135839d035e04cc07a84ab0462002c119800f00921c7c1c784c70e1608342d586f30d0601c417883a71f121ca2024c26b073a04cc07a84ab060a131c3e7820d0b561bcc3048109009109ae07a81af080604cc439827109de13dc2018231045e0f44118822f05fa384c706826b1c1d09c6201813310e609c4182874084e306bc70a80f5080604cc43981af045e13b41388e86835f03d420181af06320b460238854835f04cc07a84f509d60b4417d84ab1be206ba168cedd07bd04ce09980f5046608bc1e282d109d213b470a43c5862e03d2099c233045e0bec16880f509ce125422f82fb0266) (ReplayFast.packedGroup 6 0x2441b8495103a0e5c24a881d0f8a1c5c3a981091d421a6c099882c80131af40a581770012229424a886b071e04cc34d8ea10dc9002631c86471d4e00240a544ad87223f02004c4950d9e117c0044495892a1b3a0bbc6bd0e6e1c246b886450c8e088c753872d1fc638842b58a3e82970f5c1e383d3079a069c35e817902ee12b42758753106e1ea43e2820b00ce0e4408380c1087620743038ea10c5e1a6c0a584ab1ec60e9c33e44eb8d7a05dc2568ae70a0a13ac3d086f90e8914163ee86f90ee913ae35e84ad0d4605dc1c886bd15ce05e425683d7078e0f4c1e681a709d61d243e68201082214e4380821f06161f8c32287cb1d42088c35683b70a0a3e62275c6bd02f205dc25683d7078e0f4c1e681a71ae207fc3228ea1044610ec383875b073a16ac2558672895b1cdc38b86fd04021b5439041778e5a05dc0bc86bd0fae1bac27584ac82ef05e42848d3502ed1c1e35e86fd0ea61dd41eb83c707a60f340d381790e8a1dec351875b0e03130c7ff467385560c5c7d086728df30e7c15646f78a4e1982375c3d3079a0f1c1eb872d114a1f5c4518f4510c11b1e11186c68dcb1cdc3ee81090ee91b861878db68b230e446b78e9889d70f4c1e683c707ae0c5c76f84c30756069c793421787220eac10b86471d4e28fc2f884eb08f616447e690cd1ec51b663768fa882b30e9404f80a1037e3e3481e84a30c8a22640308223213e0e9c12c8ecf02b20dfc83246d583e63f1c10f46cf8142027409d46cd872210e2363ce7d1f311af604086b58e2e1cb437e839f04021c841b1838d1b3a07bc38746978162415a1abc1711d7d005e00b835685b3005c14082d88cf707e44c385988c7707141fa462986c614e2212c567071a237a168c21105a104c600d813084eb0e7421240e384ea038a265c5c309950fb605183ec8943085425041eb83c607aa308c4891f710d0e00d8c3e833f08140cf42d19bae0b42139c1ff1fd9002e139800a8603084c1a1426b80ae0c02121c21304d507ae0f5824282330ea46b28119087d159e2b3838d1466285c1c6836909f2385c3088a35061e080424e8a0120da07c43268ea50d0601841da8367091e288a24ecebd093a0bac7d346118a46285c51c8611085a2802308c20120da07c432282ad1d4228147bd80610b8f0e9c83e45679c2e0e342b38a39041e0e3427c8fa90dea178c2168a0120da285a2d9cd5f1ace3ea22b3c4f9071a148c51a830f142e3ebc50545238b863ff227fc64d0d06357a27cc38d072228da279c1110c750fd61fa83b089e3162c0f644ed8b3207dc3f3400d842a07b2004c009001a17c41c8839720d5050e2a2814287d7072c3228ea1094602341cf81a3101d070e0dc8181169d069635a86cd0f89020604084f283330e746ca408183f6070c04083d3079a027c04e819907d60d3c10881a50fe620b4455876b101e00640f781b9074a40f475281cb111e018432283a71d42088c7cd8629070a1a5474941a58386020404e834f03321a5c276881d107a1d4c7b0880310660e3c789903d12861b0434d88270a7612ac750809100c20692276c081033202741a78697038613b43bd875b073a0e3c6b581ef0e9913b60408199013a0d3c34b81c309da02040cc885689db0e7c1d986a70bc61a6c6b581cb03de1ffc7c987e487d702040fd80a1013a0fac249813a895b1fcc41688ab09da1daa1f5c1c307a60f341e383d70d6a0fac3eb88ab0ed640d444f43eb810206640e1869710ae0fac25684b180ce183a256c7711fd61dea1f5c7490f9a1f6c3e0839f06df0e3c14ac1ef00e1070e27f80a10b16028c0f68215042616d42d985c30b6202040cc80a1219a0f341e38009013a003409a813b02f6117c69a842f088e0a541c081c306de139434b830720d50dbe36386cf1d42178c10b84f90ea5085e33d81ca83871dc421587f9059e22520ccc0a1013a127409d418f813e027482a411f873e02a60f882ac8103070c1e383d7010214dc831408189fe13cc0fd81c307a60f341e383d7023e1ecc3f9882d0ed621e444f81f1043e191c312824b08be014c040880f0422084c35e408183f620b43d981f1043e191c31a864504463a841e683d7078e0f4c44f86f9013e024c0cc8181037222ac5a7840f031e0e942d590810a460fac03280a9096212b4040411f89fe13cc0fd81c3056a027c04e85670332047c3d4875310421f9c4198f61107a022c1c681f503020c3c2c38943016a0ecc0d1819d0d3634fc2e38db0833308542d881790331047e0fd8611043e191c3228197042e047c1b7839f073a1dea1b7c1fb043e19141118ea1013e01c46b588b30ee20c2c2788629109a22540ab86ac823f18d41118ea10c22027c1b78371071a1d7c3d688870fda3e4c1db81a11f32063c0ef81a3023e34fa2b3c4f303f61584308821f0c9a1a0c2b382130b99159e215875110120c3c1cf8f068ac307ec401821104261ad227fc59f078e0f5c29b41c38ac2070c27f8d348ac3070c0bb8567013e027427981fb042a13fc63f878b060a15822b3c1c3013e027427f8c7f20d113fe1e983c707ae13fc29b85a281830e7c06041bb83761f9c0df87e483871b540e145618f261e243c0878b0f3e07c41c78e3c838733a404f81c30f0e1e043c5805717e9070e04e85670ac21b6402b881d0fd6070c08746d98f660d8c3d646d589e6)) (q (ReplayFast.packedGroup 6 0x161c116822904560e842a1868887bf0b14211832c848f190c12343d9867e3e621ebc53b06890f4e29381c5072e0a421e6c18f1ba90df61d286688687022c116822b072e0df41a143c78c8a42ba1e0c1c5130d0e0e1018349845a08a41d0854320de374a150d00b07e60a821a3cf0d20810d0e0f98f72866b3a8430486450de63dcc2b98ece86630cfc7a743018b0a022c116822b0cd2188436e86ef205215ac7cc42c18ab60d5215fc227045a14941ca8ef51f090a6e1168229010e0d1c346860b1f5509a62a48207010e0d220f0c1e107823ea2125c5ef0cd5091e198836b0669090e1d590248467124c10bc5c31db907a6115822d0c4107961088dd083c30dac1b48543068906fe1c88cdf082906ee10181f31fc60e4410e85730af21bb471041ad876a0ecc1ce839f06c6279a0d5c38f026506960f08ec28347193434186450446080c1ce83910af61b320d0c1f31c21046681985a2809b11bc0264009801204620cdc00907f5063e004843e82b300241ec400b8012002a0abc0090705052e0048300828b0024160412580120afa090c009053503ee004824281bb002413440a3801208ca050c00903d1027e00481e4813b00240d6408180121a62024c00901f500f6004804880230024008400f8356167a004c6b50102002404e80a1013e00f400780dd079a03641e3844909f604dc2778f151d8217240cd82130376028c3eb90cd0da1028e1098009079a027c01e809d001e03641e384490336020406e84ef0a0e028c10b81be81df072408740a38012027c01e809d001e1c5c040883701de1ea41eb87e72112029c0518dc081df002404e80a10269037e053812481bb00f4004818e807b0024674803c817b0e3c0f78e108147149c3f3403d807a0204381403d8e861e6c3c48793040213e427587811cb61e5c1cf81f30012027c10f86451d42088c04880610e060ab43c1803d02cd024e6768df31b9e0374685404d872e10e201ec4ab09863d043cf4009801200f405e84c701261d4c41e804d05560c5c06f80611ef6182437980a31f52209a06fc75309a63e84401903d104d0136004803d02e2024c3d481730f121c5c02686bd07a60f1c04f809d094e207423d80571a7635846a0850901be356a049c0bd001200f426384fd012601340f981710d7a087c3228ea1024203bc3bd80a311360e8c7d58091102a018426940a3807a0c5c1558009098e028c0ab8fa0824307cc27e821f0c8e3a9c322809f014204840a5909f0422051429e414b8f7a1a8c4384145844639d2090c75b0d261d12077c04d0c721914111803d0012131c18b80ef0242055c051c3cd078e0f5c0518015048d048615584d31f421dac3a887650a9e3882077c03d062e0aac02686390c8a088c750820301260024263817102e6027c05083a5213e023c7cc821102ae3e84090903d01de1ec2090c80f10160cfc7f140ef8c7219141118f9904060e94750808f1ef6022c32686830c96187c0f9858520fe40f40d081a3111e1e3c010839107661b34090807701dd024e01e8009098e02f40268171013e028439e87050c7219143238ea70d261c6c15583170dfa427c10881570e223e8481e8726809b00241e683c707ae028c0a586bd116a1af44528009007a1af441b820302e21eec8368645013e0284026909f0ee90136004803d0d7a20dc10181710f7641b43228223073a16ac2558ae70e6e08440ab8775102611f481e886b1fd2226201ec0090d7a0f341e3809f013a05140498737116220dc0d2816f0f3602f445a85cb009a3b04108877510260564428844b0079013604f804c834b20dc3ba8ae7061e3f9c1c688828127024c38b81a5028a02f40498391078e0c3c7b083b30d3a3a9c276845f08de092c40e41a5812620ca026c343009a315a05ec009042a02f2049c145001204fc1e683c707ae028c049814b8b1a0854123409383e60e4427e80930e7a22cc3bd839f00e1024e0f9821f0c8a088c1c884390cc20f8c049839d1c2216ac710845309ba102c28786fb0bed05161ef86bd0b9d013606e8c188013052c0a280090d7a0134401881510261f0c4088d710c8a203c1118234809b1af4004814b0b960f7c0d2804d0e6e1f7445a88b120761dd2026c6c303e6087c3228223082a1f8c3ff804d110d0696004814b107a069441987170f8a08341c886be834b1af441b414b8b1a3b040fd83d7078e0f4c1e681a7028a002435e809f02961a542d885b5034a1cb43eb882d0ed6203c3f98067037235dc1f58d84834b0f5c1e383d3079a069c25681a5092a104435286b2895b1dd43a487530ea21d34026875e8297052c2c68ec103f6002435e83df0d9e117c25687750d9a1d4a256c1a50d9a1256419871700d61f120d2c39f0e6e20dc3ee87fb00ce16720a2c495032e002435e90cd0b9606941e983cd092a135c2af83c707ae14cc04f8e5d1bf2363c74e8145038a1f0224ac58d0a0906960d28561017b16347604009829605d425687890f8a1c5c004858d07a60f341e383d7034e1d4c0338495017a200c282c2131d81125638b809f1af614346bc882d060a125440e44ad8d7a052c0ba80090b1a3b0410981bf0b1a3b040fd8495095a13aa0dfc7370fba1e6c3ba881300ce06fc251839f114900260a586bd001220f445a86c3092a21c41cb84eb8872117c3674177860a35b2004c6bd0296) (ReplayFast.packedGroup 6 0x3cda110c1f308b608847e9405992a62564494837d12ae0f341d2820f121e07bc10f8645044616ac2558ea11ef601842d4864b0c3e191c31a80590b990fae088849d02de120a02cc58b0a76071420a891d1ebe36bc47080bb01e223b40b8805881e3029c07885691e710f36107890f03de087c3268683074a0f346c68f8112aa0f5e49f8f1312a50f361d2820f121e07bc10f8645044616ac25585a90a763a847bd80610c8e18d431288ed12a63b7422f859f0a3a105479f891d212223821bec90f125204fc392895306cb07641d2820f03de087c32282230b5616a420585e90d9a068c290852d0bf90d0e0d186388603084c2ad822c845714ec1a142298426154c2e042278ab612820f4c56b0b2d07660f4882f03d20764453887b0eda1254100862683b307a40ec887b06ca212c1ae8891045622b41138229105e125412c830102b20d1c1268e2a868f0964155831520550c060f481d910f60d741aa889085cb173c00c422d875610fa115c1e90eda07a40ec83a50456229c4178301072a21ea115c1e9105e07a43fa81e903b221ec1ae88910456167c76e83f7215e14dc32283250c2908ae0f481d910f60d94425835d11221db410783a50b4a20bc2e687f5215e1914111822b07f60c5c16d422b811608b4115858706f9091e75b81c283d307641e681d907d6091c22581e9071a0fec17288230ec2080c1d38259085a0aac7b2861d0f5d0b961b3884483d30764123839d0b4a161c172808b03d21bbc301869d1f323d047bd81ad0a7612ac03082fb06870e047d042db84b216ac2d484ab0a760d1a16bc41b07de1122123c1d9048e0d8c444424783b20fac22583ab079a091c15582b305ae0c54253904085af0eac1e6824705660aac113822903b60d5473382d70aae14c404f42b38b160aac1c5832504b2097c04f8eab05ae0fdc29b4247879a0b9404583ab068608041cf858b07ae09341598385095a09641a68795048e360c2dc85c31142183a123c227045a08ac26182db0812322412344ad844e08b4114822b190632143108603012201841bf84a786aa05662d7815888df063c14f83ef87e20fbc2d142b3879a162c1d5838b0566114e00882610785112e1b1888487f311c433d43f38a4e197a1f5c1d905ca0e7c2c28391011608ac11686690c8a0f541a143cd86be0d8c43a434386c6208a172c3630ec1091e3348ee883b73aac74585a283b307640ed82470b0e1d541a1838d1045076612381db0b0e07641e688750fde1d8439181ef06860b941fd43cd873a089c116838d0796112c13642e584060e7410f86450c9a088c34185ab076a12ac17d830b1d3e2112025c04b06b1076e0ed82478eda20bc1008495044e21ec3fa81ef0a56091c10e42bf8ab60b94318424b8b863b7423f848b0799076e12581db071a0afc444882307ae148c440872307a207143f74383838a0f4215fc38d1109076e12581db10720afc1fc839f0eed0afe0e287fc83b70afc116822b070620fc3f487190eaa022c1cf86790762076c34f8f750bbe019c3e384e90c7e201429d81bd0b0214ac41142e585ca0d621c1c38307f20e7c3be83f9073e0fac3b983d10dfd0fae2e18dd50b3e14ec28e86d2870708b411581c50e9e022c1cf83830cf10afe0ec8829057e0fac0e287f087d70fe41cf8766857f0e3443a424b87d6092c3aa83eb07e60afc3f7443f8b7a170426185ce87e70e441f043eb87d621ea1c1c1d30a710d26030848e868708b4115808b073e19e2125c39f07e507661c1824b03b10a6e2e18dd483b30a6c1cd81d9044e0fec12683431a2201e46a84343844e08b411583af191e323433b429b8736076438e829b071e089c116865b0e450a6e1c783030e6a0e6c37f843f0536161c38983e90e7d0766237845306860e6c0ec83490dfd07661cd84530b0a076440f8305045a08ac1d787550d36022c33441d9873607621a1c46f10c620bc2c2876d07460d0c24ac1c50fe911be113822d0e7221b4453830507360e3c32d888488a70e441cb886287f70f5c43d839310c50f5e1c6838f10b10d262c2843e84970d2412541d983e60e442c2822d04560762125c24b07360f5c3bb83910b0a08b4115875503e6076633c81d91b390f5e12583d7110a1ce43fe838d044e08b411483fb0a760ba4343867f0a560caa1fdc38d01160e6c1fd8587116e0ec434d8ea1087618fc3ef43fb871a0fea1ebc08b07360f5a1f9c08b07af08ac11685850722188434e86128497229c1eb876d011621ec12587f487af0e8c3b6424b8b0a089c116822b072a14bc125434986920e0e41783d7070622b21ebc72f0eda08b411483a30fea07140f781cb055a19143ec868507ae18fa1a4c3f30e32208c1c68453069220fa229c38d0736089c11682290a4620d418783ad0d361a7435086850cfe1784174832b0a3a168c22f856909c90fce229838308de148c1f9888888df0fcc44044538736114c1f9842d0e461ebc18784ff20d9114e116822b03b2076c1008679071a1d821f9c39b044e08b41c6861b07e6112e1fc869d0ada33fa1fdc39b07f510fe116822b011619e21fcc22d04560ec41fc869b03a6074433444238722194c32843f9845a08ac1fa81d903b619e2126cf9f049a0fe42d143b9877205f21fdc22d045619e21f9c22d04520ba476a845887d70afc417434986ba0fac0ec834887d7))))) (q (q (q (ReplayFast.packedGroup 6 0x178c0368943039614ec13180d500210b864d1836f13a90b3600e81991d6206741f5805907122e744e08b83071e3c4c4a186a10bc22e742e685451dba2d1422f90bb0895066600e819d00b206641f18179095a0c3c24184d30b9a167c76e8e1507ee0b346a485371a02144c03982e11b010f8e02c819d003a06641f18059033a0e2400e8483085a134a241ceb103320e3c78984830d421a9c30785cd0bc2178c0338edd03962b9422f851f1285134e5e589d520762b32241c48313dd10de1ff813a82db10dc6d6909b0afd00760ce8059003a0c3c1c48b9913d62a1c100839f008b07c410f864d17ae1a0c30d401d808a00740b68a8713d607c47f3838d17ad05b60b68045003a13b402c84d309e629dc0f88fe7071a2eea279c47d03ae13760f78a5289a725ec0eb84ed13a905b6022801d00b205b4256ca8713d6047c570416d80b205b41cf846b071a29ec0f882ad15a911ae3078fe700ce07c452340a994ee02a4566416d89ba01644bd906d0c9a1a0c4ef83c4808b06740b6801d033a0164216804513d62f1c570838f096101162168045073e11ac2d58ea10d36186c5dd446b871e11f430781ef00ce2a8a022c9a3038a277c1e8401d973201642568a6908d604fc02c89c10b4a00742768b82803b0e7c1c7805708e63c4c34e86a10c4a19bc2fc85e102520b24163807b00fe138427281611b5a007415380650862011408d84bc899b3b7c55f44ad833a01640b6846a800f0224792800682db08542c5811103da18fc26a824901ba05b2235c9c1073e2afc21d8ea10d36186c5c641d783e20c3c1c7805708e611ac7898375059219d42f1862b03ad11ae0f8869d0d4e18942f181d78256075c836419997322e741878abf0332117c2e68edc8257015c239812a88cf27ac5e386af165d116e24c84870079112e6d68a1887c7134c1c48bf1165e0e740f78d6b071e10b45e343cd886611ac2724389885a119a131c9a315f641fc5994249835214647b6419d84c62fac0ce8a8917360f8c1248bf3040641b432686831fee2f62124c263033a2a2402c83cd13d906761f1826317d601645cd844b022205c44f6824917e606740d584d7179106761cf869b0d4e3a841118eeb0bc60edc7678211039606745b2424984c62fac1f18b9b089627b41cf820102e204441c4806101223a8434d89ed073e05c402c84f304922f22225c26300b22fac1f18ae313da116c21cc43b1d421a6c1cf8249871e09221f1c26317d601645f7830f173627b45988bd903de0f061c68fe6861b071c06f426388960c3413189e9165a0f045f686390c8e3a9c74c8bd487832cb410081f3043e191475083ab1f1e1bdc1b4839701222f14030907c84c70e44225813f00b20c340f982631d6214c46b586cd060a117c1e08357095a07cc1c885311d6201c4695854f14ee21741f143c18a621b3422f81f307223ac46b582fb1b7613f2131c30d089601642e88439099a08041c8826313460f042f844cd8d9a098e22f84c50c7e0eac26685d31fe241f415583170ab2028c75d806f05de091413145d383e634ac23e8659163510e626282150b1a04440b884510ba63dbc21c45d38d9a117c1ab45d19f1e112a2dec4431fb5112e186844b0b7a2b7a0cfc10700ce07fc0dc819f211d16f602c89e9165a07fc0f982ad0b730da437b44d38406134a225c30d00b207cc26e821f0c8e3a9c1c8844b0df21bdc4d145ab93aa10ec56644fd872207cc2338fe713d601344ea44ed8b1a0aac31f83ab1e560e2a24ec4ed09f90c365cb830d14d207e44e0839f07f62e32186c059061a2e5c2d5849d09ae2e0a24ec305093916d61cf89c08b572e5c02c8b99061e12761c889c1073e0ecc34e8ea7093915b61c883b31da61a4a24ecb0b1d322e32186c059157e2e5c4e0843b1d421a6c3018ea7073e15b424e8a6903f20e442cc830d0765127624e86c90ad9167621b81c70b05163e0fc83fa8af72f2c2a28b528adb01645cb8abf17060e4418289c10ad30e7c2f2843a893b127402c4561861e404224ecb97093a27022afc4bb0caa13fa2a7cbcb0d462a2a29ec58f1dc914c6101820113dd10e6100843884e7117c13941d98d7613fa04ac1d90129143e0ec85d2877b07641de400783b2001a282c1d90bb113fe0ec866c89fb076434744f983b23d62276c1d90bad13ae0ec85d089bb08040ff898e89af05c427944d383fe2b92256c45f1e15119e1878305178d095e0fb8256887307f44d843e383b20e4410086390872198432283e308ce088c7108f410a1e102c2fb43cd84020e7c0f8906d08fa19141e68bc8894f0184380449d957e01ac5cc449583e61be2241c98f045e27aa22dc6c91791112e3288aa286f302841ab419186f20ddc0108fc5032110fe2ee86508347068c6b8405980b223321fdc8dd1da6186a02cc05907f6254c494843f04662554216893f071e0c0c7f381ef121d0fee4a983fb12ad0c3617d830c887f10fc4a98929040223b4836864d0d06186c4a4443f873e254a1fdc9290cb2243a1ebc6450d361b7410e86130af228fa1e6cea11f161c0202cc959074a016447d83cd07f625547a186f30d0610fc4ab842d07ad10fe1fd895512b2016447d8f430dea178c6b8892887f70f344a989290d9224fc1c7890f03de1b5c29c43cd92a625644768929041e41b432686831fee25221bec011024e) (q (ReplayFast.packedGroup 6 0x44093801500a20e2c17682dd064a18442c481a6826705440b58133030a067c1b181a3039e147403381831fc62aa20cfcaa1033e2c620d1c203073a0d8c30d81cf04da379c34e86a100c2019c29d84ab0cde19fc3338a9f1b660c14127825904aa2a720cfc305096104ce0a8816b073a04440c2819f026605c40b781a303e60d0c1fd8b2683472ca459d8a0f06c607241e8413384060e7409981f304420f5c1fd8eeb04222be2099cb21165204cc1b1869b1ed63bac1088b00833f0614101839d037e02542e6859f1dba424c22f84990a6e0c940cf81cf0762379c7b580610d4212ac57f8af71b6617840b083d104b22bd20c2c203073a07bc0e290af07ea19341b183670d0606640d58259175505460b58203073a054421686c901ba06144c289a90346269a0c2c1ef07c201c44fb40dd822201b406e801104c200541aa83c3007606a4192905a82a305ac1708151133e26844c2830502660d8c6f881af0d421a9c13681851ed612ac4d386670bc614ec4cc8493039607242b881b312ca032c0ba8da31b66093c12c90b513390b860a889a106c606147b581bf13310546101839d03de071485783f50c9a0d8c3418150851b10b44f24273855a01c45764271861e2c7a128c1f300e105ae0b58391071a36f42168b9282d7094410782711eea351c6f380610a7612ac1c0816b06f9095611c828d065601cc12a42718b2a098e12c819884a3266c1ce89bf02da0e3430d852b08523dac34e89c7135a19fc0df89891ece14ec128842d137909461c6825084ab0dec1624251874e0d541a98259063e43544dd41bf8222084429e81bf0b9a085e2cf8edd093214da0dfc493069e168c1ff8536828f0e340a3419f874e0f0c7cd82590d36360c0d64199874e0d541e1853b070a02bc7b280610d3640b417d81ac832b2ad455481b904e106167f189db13520c1411241838b3e168c24985cc82ff07bc4d4416d86c626fa0b4c38d071e274a0a8c1ab13a5051e1c78bc2825314bc4e94121837214bc32f400b82e204441d48215098a128431885510aae3d2c05086970015047e4a8894f121a06fc48d411b84b20a7a085c1bd19e103c618c82da81830d8c5c940bb86c63dd2051c0a304a900be0e28f94803b00740ce9097005e2f145cb8059165a00740ce89e901822a1402b810b15be40042638bed074a0714857840f0c8a191c3258061044618d430f8ecf0a7615145b08f5f1b5e28ec05d80f0821703045428201165a019c0e28f950c8a191c75086251ef63be45f6845f042d030659681ef092608cc5f683a5055a0d5c56f40bd8556144c09040a9880e0b1a017c02f003a425c0ce408986c629ea02ac3631b39011603381ce805f00bc00e80550112080c1ce85a500b202a42638045071e29dc4ea906d0c8a191c3258ea1044618d430f80911c42018429d857b1ebe36bc58d842501760714078404584060e742d28045060a0c2c53b89d5175a07c48368d9d0c8a191c75082230c4a18d40488e2100ea15ec2b9856b1fba2c6c06f8a2a808b386402240a9873a02a41c78305017902a605489d4817b11ac70c897a81130074017805500b202240ce809589260d5a044c2cd073a02241828acd13aa019c05781cf0ae6128a044c39d1c220ecc0f7869b1d42268c0848aa280ab00bc00e8055033a0164044900117962a2c7588531071e07c4128408981120c1404a40898112025653b89d5023e2b32044c38f08d627bc4bd898f0b86015c1398edc80ab067402c823317960e3c18282331d6227bc1d9860f00ce1a9c0308ae50bc605c408884c702d208441f28b66808b29dc05e8a52805f00740ce9097033a01645c1802f14d201145ce81ab0d361a743508ea1044618d430f89c101823dec7a08f99157e0184255853b0a8a2d147af8daf14322c2c05d81c701e101162e189c101821332017c23309262e740d5869b1d4227040848357157d007600e805905ea067400e8059165a2fa45cb85a5038a072c32586490bc2177c0178adf042a18fc26a853b008a2a142768b2d038a072c32485df0c9617842fc86470cde18940f78bc50ac2015c239812b02da01fc03d84e509c20b1c0858023086212f408d8350808b14ec00e819d00b22fa42c583eb02221584278816d049228ec0b78450805f27a41008b2d038a072c3228ea10c92177c3168647011607bc44682ad00ce0da41b98377200a0234022842d150a041c8428f1b033e051c0bf8185030612cc5b080bb005e022410981b70bf617fc29d84f9077a10cc2bf4045965a07140e5864b0bc217e4323867f0c6a07bc5e285611f06432c03e805502a22f542958b4f032a0ccc0c281830129007600e826302522e645f88a87073a080c022412980b2098c0cc819d003a0c3c09485cd1dba117c29882e107120dbc1c68a7a85c33b7422f83c1061e0b821e0c531061e27bc4bd8389a0da1914325864d044617843418e2109ca15bc1e2436f89ba3842170ca8b17b607c41e04129861e2e747b485cd1dba117c4e0820f0d9612ac094838d171904a6107830f0766250c34d86a10a76151475085e1168a02446d6806121222862055c46d015604a2131c199033a01641f5826308ce2e62131c19d03320fac13182cd871a0e3c5dd426380b2067400e819907d60b341c482630a623ac4170426380b214c47588071076607bc34d86a71666) (ReplayFast.packedGroup 6 0x1122007c00f08b5061e0f68187019e0de20d8c58d0411066e12d841b06a904561d48630807b079c08a81b10aaa00f206ec3a70c62156c06e819a8077097401d42ef874e0bcc1788f0d0562108478742ed83da0b84794835285c30e1c0c481ec85a70c3c1828ad084ff0a2413f8d0e857f10ec56242a1958610ec4e2429786c62e42146c303035d09ce1b18b9484c70ea47a94227840607f44dc421789860d1a092c1250011069e1b183f4832b02041c0418f8752089a0bdc1bd0b0104861928216823f0aac18b82ee822705c477140d1860a15a2058cf7b1ff63d02022c1ff0c45002e022800b0426156c1d486310992044c116400d8b1a044400640398402188a005c045001600e411984c301a204c4090839f01620ec2068c1950f2902c6098869d0d4e3a9c2f181ab040202c4311891481633bfc814404384b205ec8204039823e096402283550086031c01c40438016047c022842704b20d54794818f062a361c17d8325070a09942c6811d0b9e3e3c090839f07661a7475381ab0c1e018474985b7033607b41ed81270076034406c80b1034e39ec69380431bc5063e213832504b23f3c0bdc2a10335047e005879502f60c7421685cf023d05ee0c78045001610240bd85cf09523bfc7444121918a048446941bf873e3dfa0c7c2ab037d002e005804502f7031c089c3a900720d4c1aa832504be098422d803d024e10dc2d140398ab615442ab8159031e3ca422d80490b4616c41ff84f102f6044c093803500720dfc22941b387520afa0bdc2330aa2155c0c7845b07de03fc7d340c7890e09042d1407386c62efa005c04500e6031c0bd85290016130c81781950b2a360c1b38663155e15941d9839f0d16189c4e54195863209647e7417b8d92031e03980450b9e366c7c780c70a520654146817b0b4e06cc30784111fce019c0f78aa883671a2c2bc85e882f712a403985cf008a3e3c0638529032a0a347218e5d1c160c740bd825901b238dc685802905b238d414b85751ca106560b68093073e0ecc34d8ea1087605fe1b18abc818f01146cd83a90b1a0aac1c5832502fe133c06390d11f6211dc1b3866282ff0ea42df81e30c22100425f818f0aa2031c09d8139016205ea039c045036601cc00582730a520b84817817f073e073c1d880670d3a1a9c75385e3032a098c814417f82fe0ed418281c5133d05fe34e86a71d4e178c16981ff1ae205fc10f42e18a5240bc17182e1076a0ec4182839f13790b8634d869d1d423a9c21d82e085c72ab40de8a9a85c3266c32889c684e71b24039c0450b9e0b840398f8f04e60a361878305051909ce02285cf00e63e3c19b8e83063a096473d827304ca036469380291e6a19942f680131ab101ce1d48d591a4e01cc03c8d891d060b8c20084bf0b7e154406381e30be90b862e7829f8952094474841b3808a0a7c157800b0d92159429483b507620c141cf898b13a606cc4ed42d3931a3e144ca42af8b9e392a14fc4a904a2391a146cbd115a212544ec427382f6387a131c65103e614947e98af884a33c7458885251611024e1878305170d0116022809302be094212ac3031fcd0946022809312a224c475488d50796080435385e3016f188c48b4093812601146c380b70f2a098c306416b86c624f205bc045012605ac6c38f910d4e178c35086670406379c255826d0a7642bc460890d12163dd403081cb1b6615c41278259016e0bf485a4221918e0d8446541219196230c09088c08357249c4978e99120d069e1b18927129e1964486415f86c625420a9c93112c63e144a84093885a024a063c49b091200f2049c0450b9212a40498795018d04d60d580108127024c247413187220e344a74093885a024c02282590261024e0228093026317243ca811f8952031e77f8e90816f248c48490af1275024e030804506aa069c08884d70b96024c00d80b702de04e4244811f02ba057c063411f82de02c429d8ea902020fb40988e3f03f6047c0a9869b0c35024e08880610442024c09a40b7816e3c6414f41539d42088c04885a911a9024e0a98092844304440b781348127011404983551176407c47241a78d920c541a38fb10b123ccc2108489034d06fe1698e8b05a906ce0ff86268357049c15741a98616340a0d1c45b0b45067e1b18bc280a30dfc1e1404580a201141c6839106d2051c5f38b9513ce2cac0f782ad15ba066626b83ea808b01440224185967a094459f41518dd2178c1ea413384020e7c0f7807108fa2f4a022c133073e01145898b9506c614ac30d869b0d3a1a7c7508ea70bbe10ec74c8ac71752060c0df8b4d212606f42c180950b9a2e9c76e843509322dfc29b80dd864a3c8a022c133008a1b2421680dd02a22aac59e806b167d0546100839f03de19641394045826608041cf818502a22cac555836300890616099839f0402054459583630c361a747538f85167e02540df8b3d160607041e8415183de071431183f50c9a0d8c3418bc3060a06b2099c9c913ce26ac1b181c507a227e409981ad060a1b244ee4133939226ac0f789e70d3a1a9c75385e31f0a188c7e989fb03fe26e40df899680a301441c6839102d604cc0a8842d0d9203745f1903b15b505461c7838d073a2c6429481ef215e0ab43228acb044606fc7144133871a0e44146816880a30e9c0a881330556066406e826104be))) (q (q (ReplayFast.packedGroup 6 0x7c41c6852b0442148c75485f711a908861c682fb11a2088418482f70396231c18f86470c92193433f85df0d060cac2c183d5046e10bc7d1801c85b707146fa422183e23aa446a88cb04060e348368d9d1c321914110835b05f6088c16d45ff819205cc84545fd8d3a1a9c75385e30396071446e89a88bf716dc1d945f784060fd22fac38d0be306b470c86a71356178c1ee45458062165c2a2852f134d17be585812d15e516865898b050b422bca05dcb091626083c05d45e7841e082c56345e5918640bc46a4235934e26ac11a81ce834f07140d345dda15e260a25ec1ef09791556750822307b30f6484041b9837215520dbc213036d176652d82751499175e52c85e68ba704bc5dd45d19ad20c4a2e5c55b1eb516fe2958193830206f40c945b7838a15922d6c52b0b5916c62e6859f1dba0fdc17945ad837a43222d5cba9173a009e1ad802681eb2dfc07a8b40890707c424145a78b4e3c1a07bc473060603dc1d645a9975240f45a5457f8afe2d0a2d3cfbf09c9163e0338fee8a6329bc4748a6d0722099a096c35f025907f634e86a71d4e178c83681fd0a6226da2c4cb4d0aff081c81e80870d022e52142c28511e201c454a407383e208041cf807108fa01ca201c40305bd15ee1c8838d17cd15e61c8838d150115ce5418a97050a0fea044c35f011115c65388a690adf083c242456d8376279a139c59507c209ca113c227043d15ae269839f11891586098853886d70f3c345816d099a1a8c30642698396191432682230d060f5413a89e6825b081c043826906d604b22aec38d06ce2eca2aac08703b9134e269892e8a9f0e341ea83211ae514062cf85010b4511661b18b8087db0d8c533415b9bce351c8508f7481ef0fb435040e5891e056c1a340e39caa116407b80e301c90bde2c683ab05ed15164f1803112f114c64da803112e1147e1c7848483d326fc4e4838d03d113264e289bf0992272227ec38f035a0c14754860d076113e61b1894e89e70e9c08f825f013b027478544eb86c6278a270c31f084d13761b183671755134e474858f124d134630d8b92899b0d8c4bc4463862e118a264c38d04b912fe1c8838d17c5112e1d98f130895107e1c8838d13c907e623881f9083d0fc6187856887c7186c5c841cf953626141cf81cf155207cc1fd8aa0839f23cc1f18a43130a08141af8201073e022c3df842d153e0e3c18281cf025a3e24242806500c6020c043869d0d421a9c5558a990bf2178c1d5823304261a44553807103a62a84119867f0642188415c807f065a143c132843507e20c7473f432d847a0cb21f1ca9b130a0e7c72f864d0d06186c55043af86c20eba169c3e305a512f6100836c89670c3c2d944b19c321914257c2fb06b10b2e1658e5e895b0e3403844a1810e02d224fc391071a2b6a24ec38d0a7109c61828270890b0d7c24242db85b600721d7c30b075d07a61af81e888930d8422440bd817a418a136c35f0a8609b224dc391037512162a18d4688d70d9c1b18bb488030d7c7f1428583e6100213fc35b178503b60c081f50c8e03b431a90b884f7121431e90c881db1614322864700423a9c83a40e984f209ea073c0ed04fe039c0748d2884ff341c0758e4c81db372c6f280ed19d509e613c827f08d509e613c8285050e344a13dc27b1a3d0f1e1e3897c891707bc2a290b90c663b3a244c0eb0159118e11b8eba818b083c75082231ef601847af901701890f1e0538968839307140e440fb8b3e3b741fb80fa818b084406240b99e0602e20a1c18103de050c1e34457977a0a9c58e44478b9a111a145c1b9217100fe0c68f5680530a2c01484eb007d111e76e86ab0b3d0a9e29581c2839b0714302410d854e12bc231810d08ad017602e81cd03b90fc682283f1088d07260e48a0c890f160c19f857e8137026404d80208907072410d441f896a00ca104c41f041110a61d2808b0b0e10a47cd447789a242ba236c39306250fc624c83f10b4511ae7358e7f05023482233c4990d2d116672a80f7093d0af66fd8dfd057a350a169c2d311ed114e1c885f08293084c2e08149036d112e18788c8856f1b7415b86e28147132c2e180a309163b721ebc1f103de296a15cc2b9065907a62a18f66837707cc101839d1fc606ec1eb864704463a9c0f48e2088930c241da443783e207bc527443383fa08044d7443188e62e92214c31f0cd110960f881ef11cd10860f8847c88370c142b64407819203fa201c2a500c212ac7494187888a287a062c0c91b2e031200dc01b030d10060f88a9684c7170c13143ed8bc236b21f5c303201d0f8e181830511fd0b9e1c782e687c309641edc223074e3d947cc838520c90ef61cd83bc83670e140d943d586b61162113c201044d0816005801c828708140a143c183e215721dec38d0805077610081dc853b0e7414e43898926168a1c3c1ff0402262a1bec1ff040608044cb437b83e214e21bcc1ff0402264a1acc20f04b20e9c7508223012201847fa8617095616b41ac4377871e0e345df423b847a08ec24e435183fe0d421b7c5e31b150b9e2b6869308f60dd4173435188f61b3207ac39d01e906861c881a08667189476e845f1df10bce1d38d2c85e3411410441878222061a146c2e1036109be1c7828c84bb12d4137425b92c2234c7a1896284130fbc223400f8b16003c76e419b8336) (ReplayFast.packedGroup 6 0x3ca04dc69b044610544d6869f0bbe266c28e835f0a8640e42c0857d1312071c2178fdb12cd01d67b0893100ea2314107869b1d42088c7bd8f411ba6018425580719fd20072020c0391ec201c40208b0f174a07d41fd8b90808300e47b080710b9a010437080c1053d01c62e6804100723d8476e859f00e20f8c24b830f076a06b419b8bf680e3173476e84970b3e026c01c869b044602dc0388ba6816f010404d80391ec21a6c2e68edd092e117c2cf80b9061e02dc0d682231f5102de35085e109ca10bc34d8ea11d362b1c6d68435143e2dfc2038b4d040e3eac04883490039026e02080391ec2266c4e489c5061e1b844e380b90b9a3b742cf845f0a3a36544c4809b0163186c4df409b8d361a7435082230c4a18d42f084151e7e13944d68967011310bc203404180723d8446289310082173476e859f092e01c4379868300eb186c49340719f5206b2020c90703ea24b44978db70b8a00c423882fb12461b7402083591d42088c1ec801c80ab16dc4b7403980aa01d401c809b01620e7c0fe81ef055a080469186450c8e3a84753809100c201c405b80df011102c604d897907aa007426683c5076a25fc185821712e9026e2c6869b0d4e3a842f1809b073e080421d809100c2348c15582f703de073c26a863f06fe145c1a6832680e329642bc80710e02295c5498e9914fd026e35385e30d3a3a9c4b7897903de14d474c833b12e226044b680a3099a0e0c4bf403980ea015401c80b1073e06ec05e8579013615cc19a83b0817b015401c81bb00ea02c4100839f02a6348c3228ea10446024403080bd074e00741ea8fa9150507f630d8a5082a706ec2e68d231dba167c322849702a506ee0f783d71fee29420a9cea10446054c0d6c01d020f0aac179409b873e15e41d88a59055a0804045809100c2087c322864704463a9c08381bb0b0a026c0d683651d322a0a0d6ca51039e0f540d641bb952e29241ec81ad8b8e0072083c201073e29642bc8071055a0a1454981070f6e0d920a9c3d514fe07f4541410784020e7c52b84ad14a102c64bc8983071a13347c8403980aa1a6c35385e30162041c750839f04020244030822300aa054c05e83a70071054e15585b10073007401c85d8820f080435385e314b2087a058c6a70bc617744b7407580aa22f4475839f040201d42b183ca80eb10941b6405580aa0e7c10080b11cbe1914750809100c2193434180750c2617a4208835f061600742478d9080eb01541cf82010162397c3228ea101220184326868303e20ab403a80b706be007438080df1f1e186c56d40df87520acc1aa815900a102de1e283cb076a0bec3808ad909aa3b1417b40b180ea015416580b1016e1e54100839f1cbe19147508f8b091d02de100839f07620f2c1da8131121a188c2918645129a3a841848091069224d2058c6df003a08041cf83b107aa0ed4098890d025a246c17d86230c8a3a84316809100c20eac17b8ec509aa056447c8327020e146c0a4407580aa01d4058839f0402397c3228ea1012201841db864d0d0610341c881f1055a02dc0dd80de816f00741988d4a816302c41c88201073e054c36e86e70dd21a0c2f18613076602dc257879482a70e442c981bb02a502c61cf801d05960d7c309407580aa02c403a839f0402397c3228ea1012201843268683044607c415680df0c0212ac110829d091e0e9c77d82b305f615740d64221876a0bec77d40df81be123c23540df878a0f2c5f285c715b901d600e8e5f0c9a1a0c3228ea11f560e7c10080910c8e18d4312822303e20ab47d483d500c22f9c6a58b2b15ba2d7c6af83c5038a01d45f29063098e3d7c28e80df147102c602a81f104420b6c72f86451d42088c1b7894f12a20aac1d380b10b610dbe1cf838d079606b43ca84af02bd0b6e100839f0d361a9c75085e3012202dc03083db091e0e9c15987950ac108860f8801d0dbe12744a8812f121907f61ec83c480ab07c402a840105ee07f42618221003a08de19284f284430c544f28423134107f602a84010b4a0fe40f885cf1dbe05e4110801d0602107c25481fd1c4e08dc2a285250dd20dbc4c6423793ee1a2c1e2422180aa10042e78edf0b4a0fe41cd8221046e0b6c37083791ad90fe646088d307220714211852707f2197c00e85e511a110060f885c904d2100420f84a90be20c2c24d856d13c9126e2fe849b0a4a353c2f48e2713a203941be449b9fee27ea200c1f1003a0c544f28423080226aa18ac5fd07a90b6e7d789a884d3234c24d88d4846f0c3c4f14221871a07c41cd83d506b61a742eb8ea71f1e15144ca40558442015416d82fb061e0c2c11b82690a46278a134c2ab062a12448318ebb07fa0bcc00e81c504d108de155838d0bee13ac4e78315038a14ac1d582f703960c7c32386490c9a19fc2ef86830656160c1ea8237085e007415982988bef0aac24890631d76147411b83fd05e600744ef854e862b16c44fc812f00390b6e02a822105b60c5417b85230556278c0e28faf07a200741b383250086272a18ac2ab0bee0c5c24890631d760ff417983148bef0aac2d883159f5e007216dc1c506c637d2021c3150085015611081f105b60c3c4d38523135626841ce8203071a015216dc9a103e217d41b18523076a269c35383d10bc6070419d8999039e13a427642219182183446582db038a)) (q (ReplayFast.packedGroup 6 0x244c06f864d0d06186c48640df840207c46c58fd30906073c48288d704c63f74064891712120d9c0ad404180a200e401880df008204a40878305038a072c326868306d60ed2087c38f11a609a40e283510a4e22fc32f818f02a5037e028838f0072037c08780d9025205ac02b830507ba191c325864d0cde17e4341807b00fe0ed41d9802306ea0b24162845f08f20a0476e80170b8617d20b5c12902d61934341824b09f905ae6c590af117e098c46a41298252075c18281c50396193434184eb076904a646881c50606072c32686830c1a0ed2087c03900a2037c1c7810f00ae0c1409483dd0c8e1934337868307660dd4164845f1dba170c27e412980a200e406f80b902fa03bc094410f8072014406f88bb04a6191c325864d0c6a1784341810f07d6234481784fc821f22ec05381c5017207c4461828b021e14741dc40df871e230402b81d7060a38644d389ab01be098c2e186470666073a0a9c9b70d46230a094c8bb03ae25aa039c38f05fa08e41b080730d3a0eb41ba837307bd01ce337867f09010146018803900a201cc1cf81f10a5204a41bd836302a50566100839f034d054e32c8bc082532c841fd8b1880e72f344ed899f13a614bc6a785e913ba0e1c274843280a304a4100839f007207c4018805102a601cc1c68d870c460ab43228db504c6051c1ed825909ba2eac185822480e70dec039824b033d01ce26e839f0962397a028c129073e00e40f88031088e054c03983771b0e07141568ea507a236d403084dd09aa0964028407386f601cc0b5415383e22c641c68628825300c44cf88c9038a072c324864d0bbe1a0c4e983cf1b423fdc1e2853b13ba0a6c4ec409b848e4302021c39b008501064d486a3118100e600e8031008214a401c4041803a01041c7803983e2026c01c40bd8996170c2cf83c90092375204dc35f0a71010601c8201073e026c0f88031017a0b3458d80410c7502f60188201073e07c41af80bd1b3a36d41568d86817b0d7c1bd838d163204b40e28b5101462efc1e88d8680730074018809b017a277c0b481f107360ec434e86a71d4e178c01c8129062a2792094c3dd01bf362c0f888c1039e075c7e989a70146266205ec99f13aa274c0e2856507a902c64fb89e3004e269a04dc09b003a07c401880b11cbe11f4326868307aa2f0c2e98b18816300747588169016227744d583050bf502c60b481f1040638646ce83051f0d026e018801d01360b2c05e80b101b704bc48540bd928e02c61c78f88813700c446488d5071e09b2021c35f0c7501061b18bba80731a4c51f8129133d00c601c803112e629341cf804114de07dc1fd8a66808300e401888e912e601042918a6d00860ea4533838d07e2291415984e901b5010e018803912e623a41cf80410a4629b4187801d1abe1a6c7508e9b09da2912018c041008602f40208043006200e400e85230161010e01c8041013605642b5803105560bdc19280431aea064c1cf80df075e054a0c9c9c5137e11244dd41598082026c1d480310072064c15981ad073e0f8c18783b50b2a0d540ac8346835b27140b683c483272314327892682a72dec3708b7c81bf35d41338b90813700c400e83d50072026c5c88bf70789026e1ea892680630104018809b017b0bdc2618236813700c434d86851d42010401c801d0736026c1d582f70e02130c08f831f00c2093c04881fb048614ec5fb8344813701040188523007201c64cd8423138d00c634e8ea70d363a840208039013601c47c782a100620afc4e34071813601c434f85df0d363a840208039017a037c58782a117220a5c31f84e90a5614ec0bd8b4881bf1a6c750839f1d360ea415982c1073e1a7c2ef869b1d42036c55e81cf02fe2ab4171852b040e160c048843500c2123c55c40db85ee0c94155821509aa04941468347208e0fbc24b8595029e386a05ec071008200e41d482b3133626fc0fa852b017a0b044d640bd8d3a18d40c9409b80821a7433f8039120e249c1c683630a560bdc18f832e80eb009c5d2407180ea010401c809b003a1a6c750839b1d361a7433f84ed157a01c40e7409b8072266c00e869d0cfe01c44df40758072241c34e801d0cfe249c038c38d06250106038869b007201047b0861b14cd01c60388039008225cc538820f11d23d8475082231d36024452280610b8e037a038c039008229c447489731ec229b4187809b0a6201c403a409b808200e4526869d1d4e026c0388a671d3229ba04dc041007223a4538897314da0c3c03ac5b3003901c615585b0808302f401c8f610082026c03880751aea0ec4139825109a21b7406d40bd8072010404d8071003a02c66ba8f8880eb271c1c8816d076101c603a84d91ec20ad434d869d1d42088c0588587017a022c74d8f7b21023e647a0806100c612ac20580f31aea18841a0807081e7115425d85d50d8902f634e8ea713363d1c4e340b18d3a3a9c5898ba91d322e5204dc039008201d47b0809b016203cc05e801d07aa3e242a18d5f06be078405782fb049e01840338ddd157903ce30d8b948163026c020869b1d42088c0588f7b1e8201842558fe90446037e7cc8543003902c601c8041016202f68318491017902c600e835f20c614742488b9508c6153a04dc04100723d844e480b10072418c248809b003a02f618b8ebb07fa041a05bc0a7038e) (ReplayFast.packedGroup 6 0xc405540f59aea002c00e80f186be24bc2dd89c681bf081400340d1887616ec75083910d360f1459d40c58846234a060c38f071a2c6205ec031034902ee187830513b102ae0b88450815307fc02140898b5e0d4a03fc39f0402073203dc37d0c4501ce13c8cfc80bf0d7c2064029886a08e402f802880cb0d6c2a7405f87260cb2018c6a90061016e10085e680a7073c552404b823a001a01ec3a7009500e60f1803c8063079c124400380be000c02d402980520a3a011c48d031e3d6a00bcfa9122d001e01c800712e60e7c0188a65071e293453383ed0a56005c01188e9060a03447838591148a1a6c34f8a6f04c6177c5388ec7041e056c06483db13fe09640e3863714c5008e00b8039000e0fb45338973073e022c0188a65071e2934534832102be29740118a6f11d203442b880a31489008e295838f0b0a3d1c15b8590802f00e40038a4d14ce14ac1f68973073e00c4532838f14da0c0c78385910d3e29bc2ef844711d2034452280170c7e13a429d817b14b9005e0038039006229945338a4d14da0c0c29583bd14d1001e01c80311b7a001c5fb859502da09941cf845906c6249c584830501a2106c1d9817f01821a6c34e86a1044618942fc85e1002e0a5c1318072802f0c1402b847307d602a403f807b0156008c00b4007807200c46de819f000e15ac254825101be015c18282e7076a271c588869d01a2189431a8ac5061a28740b98e1c800f022419b819f007200c46de805302d60ec434d8223000e01944df80bd00e703c45ca4065833e00e40188dbd01120934029833702d6001c032805707621a7431a86250d36088c03980bd017614ac186825906320f6c0c38298817703c4589407380ae18d4312899b0a564074186896680cb05ac4628065049624c2032c3b10d36088c078400787621a842fc869d0d363a840398007137e2ddc068826b017a2af450b8b9502e63dac0628b42800f0c1402b867f01ee02f405d852b035a130411e8239103203d45bf819721023dec0318065000d02ee06885a1160a2c4c0e780bb04d6083c6f38061141212ac7af40f7933626ec2958239098101ce33f819280a702240cf8039006236f4223810f073e0ec434e86a10c4a19bc2fc807304ca058402b83050352014c5c8847301ee02a403f807b0156069a029c03100720e7c1d8869d0cde1a842fc81a903ea0c1402b869f0bbe19fc34d8ea10a56130411e81ad00a60a84274863f021610aa0d6c52b06463a5a0d4c30500ae2c3c23982c9080601ea0b0cdbd120e249c295839f07621a7433f81ba80e736f41cf83b10d42178434e867f032601cc5bb8b9108e60582039c057073e0ec434e867f0cde01ca0c9c907124e248c295845c821f266c46289c5137e07d418281ad08e61a7416f8635095604542df89ac8113067c01c80311b7a007408783b10d3a3a9c349808909a609445c983050779022601c80311b7a043c1d8869d0c6a189434d82231d4200740cf8193011206a47d58fa9037a015c06880bd172a2c4c0288ac70a563f741868a1e837b24641f489308353043c1d8869f0bbe00744cd89bf0b5a26b41f489bf0b5a26b429581e9139226242a18fdd0b02071c4b34089806200e40cf819304ca36f408783b10d4217842fc869d0cde054c04489271722015c182847301ee0b1c1e6807f00f6069e0328016811300e40188dbd033e02e40a9810f07621a7433f801d034e0c4c04440998afa339c1744053860a015c1d886a10bf21a74312847301ee04ac03f807b00a60264032850e811303441828b0f0bde073c23980f70b4e022450441a7803a36f41898906832709346de810f07621a7433f869b04463a8400e81a71f5606a47d481d7037a249c5a18b9501a2064a0ebc92316822dfc06880a3157106f609482391626170c73941a9849a36f41d886a10bc2102418e8e6903522ddc5c8847320bd06a61d8869d0cfe08e41898b04834f266c4dd8129137d067e0188039137a067c0d3892503520e7c5c0861b0d3a19fc6de8b070a5606ee270832e83530e7c5c0861b0d3e177c35085e10d363a846de85bb15762dd40d481bb09b2098c5c5820f0d8238947bd854100c60e9c079842883772e04583852b170e111c21a83a9042a15f480684e2834f0e7c5c0861b0d3a19fc6de8b07062600720cfca07137a2c1c5c4839f087d01ce0398b7b160a11cc181852b20b1064e0518abc831f14ec7aa416b84963d8206fc4a50b9e037c746415f8a5606f413d4153871e043c4cd89c1138a26fc18185d11e0d04a629590d681e3083c078410f873616d203ac0751721037e23d843081530c0c0548f1280a316245ce4041841e3dd419f80ae80730144020839f00720e3c06f84bd07660ec4182856281bf0e3c020839f0072239c18280d10766183c0e7869b0d4e018411185e30d2227f406f801d07ca292c27480c90d8e296a06fc039008204b42ec8a4b09aa03240d28f9680a3010401c803100a101562aa88da80a310dc5278a75071a0562020c039006225dc45e8305099a01541da403980a20e3c020842100720dec72f86471d4e1a4c27c403980a20104210838f03e2095401c80df021e092c020839f00a20e3c01c842101be07c41bd8e5f0c9a1a0c1d982fb04021914750809100c2088c0e2815f1c063884255822a821f05644a640df88420e3c0f88255073e)))) (q (q (ReplayFast.packedGroup 6 0xf5434d8ea10446001c0008111001e084413a802a8067008c00380df085a01944984015873a080c14a4003823e0aac00a825f07160c9404e4001800e000c0008023132e073c102812f1311000601980030002001c3648007041a08140b484848067000c01189e7000e08141ea86a70bc6000c01189c900f626aa001c001000600cc02586c9000d012e03f819d00aa13640e785290096083c02d8acb0fa22af456d830502a2114c51f86c11c4a11d423285210816157a02dc1cf00820d6c01380db1589015603f819d0a520e7c21d84390b763a841ad86450d362f046b88092809714a4011804b039e2bc40138adc8097008c21c827f0b7500ce001803300fe0674021c20f0262010c493894f03e6015429c404380fe06741ea835b0d3a3a9c09881ab081a14e40f78914806701fc0ce802312a2258c0138916800702a4001401f921a25440978926800701fc00e80010046001c1c4805b0a3a000c00f858f1b6a121200fc02300b6361c242400380fe0e7c01181471a960ec435385e3000616ec05e40038046051c03f801d01ea2542000c0010006007c018c0070162081200fc0a9000201fc001802313f2264c10689eb0a3e2762001c0df00060004018801f083e08bc0e78995004e263200fc0a9003d00c61cd8023132e279c4d5838d06b600c4264401f804601fc7588003000205a4225869b0d4e088c2f18023046a05a4018801f1b7e2622018c02306fa0a5200fc023132e01144e4400381be00040118ea911a222fc46a8dbf0de61a0c1ea88ca800300c40008003003e00cc06f82b515b201061078587073e022c1c6835b0642351c7ba8de70cf2153403180f28067037c00f8001041e000c0e78031073e02a424f82950085007e0018023006200045778add0046073c187839f071a0ecc34e8ea71d3202a4578400380620004001903b003e02a425f401f8002000c0188569087618243798f41096e12e403380af20763a8434d86031d4e0ad40258007040a0f542a58b2710fe10b45f181f70121000e00080230006007c1c68be4803f16ec0118be5000e0d6c1024003800200c41f8806b071a008c0548be6800300c400080df039e001c2168901004e23e2000c39f00be00044898dbf01be1bcc34183d51219000606f805f00620ad405480c1004e25341c8802703ee161c105839f011636fc25a81f9035e097437786f10de6088c6bf803306120cfc19e83391d4e025c0428083008211a423084df0c82165c03482a90bb614842f685f30a0a195c27f8003047e105c0a080bf03be00040c5801e8183008c12d86f30d060f544a7405f8062008c48b80a912c6037c011802712a100c6018805f05a601fc06080d10b662b32068c07f01a2007206dc38f041e0e7c17c40d1871e15ba060c02315a62bbc1c781cf073e008c02d8295158d02f60e7802300f62b1a02fc07f00bd02462cb85990a5a0764070405f80ce10e402f903b015e150c5e3405f8872008c5e9814707e100c603f80590046016c0188091071e121402f89028123036c4a3405f80fe01640118f89090a1a9c48b85e3008900c60118931125a249413788f480572854462402380be008a014c0310019008e01181cf000e081404880bd005200ac36481ff018226a40bb899e818310e424a8b208057001c01181cf040a024405e802b118102f601189071aea043c4cd4091846600a2047c63f09aa02f2014c02900bf01fc04c80068053008c0788029000e081402f81cf03fe23044d485eb134d017e0118029000e08141cd800b039e03c42c688c1134e0c3c1af8fad1abe070435383ab085a26642f1899f04260cec1c789a103a607441908679054a0e2c02f85a308be055c7de82de80bf144c19340298046073c0788007040a00a4015835f01a100ae02f89148053001c21680230182008c0e78007040a03c47c4869b1d423f844898023039e07fc1cf869b1d4202440348007040a023c0418fe10d4e178c35085e10cce1a7433f81cb0046001c102870d12160c0c348835f121a0c84014802b0a3a15dc08c40f181be042c01181cf022602a40788391021e241a089c023133503c66ba80f0821f0d7c2dd410b8046073c03f8dbd17ee266c01185bb120d03d61ea832106b6058a021cd750086009c4df83f11579024e03f801d07aa0ecc49383051701010e4e383f11589008e02180a9000e01fc00e835f0736008c0e281ef008608cc03283d106ee0fd404c837880cb0d7c1cd81c503de361c1fa820111922344465830300c9008e00380f500fe010c119802302a626f2011c0f50086008c03f801d01260266006863f09aa01b405e806f0021024e6de835f0b7608cc0498abd00cb14ac1de402380fe00741af88c50e2a2494003812d071e08cc48c8f89125a1a7434f867f0bbe249c29581ad0252167446c802b11ea05bc011402b80ca08f4190838f1f121a7c2ef869b0d0a3a84181835f041604347da8399005601a42828665013203de29f8547047503d602180a9885a001a03fc00b000d00c610a84c5015600c431f40438086001c00584230039010e00380f503de002c00e81c506be010c054838f01ee2f344a2807f07a201840898bd081ef135c15740a9801600740e285651f11010e0f7839b00860e3456d8131055a107a021c1ef008602a4100899481eb03d456282150016003431f84d51f1e) (q (ReplayFast.packedGroup 6 0x35c05c83a3059e3e545b686450c963a8430f8fb300c2131c7af8a41014e02dc5dc8319000a01dc67240158042000485f8007004600047e4802b136625f401786490bbe0052015c0010c7e14ec0f783a303723dcc32485df212a2d6a010c001000e00844f98ba1151e08040e28f950c92177c31f853b212a2f7a010c0b90066008400380a3066e18fc015800112fa27c40be803112d100860008007014618fc29d8021151a397c32485df212a2f72010c001000e18fc10083a303de028c00c8215066e3a9410f80610c8a023c11881ed07de041420384d50402022c0f781c502fa38147008c591b72136c010818b1e7500ce00380a3066e18fc015800114d62e7c0be8a1b00630b5c765402b8c7e154c1d5832707160ac40a583ef080d003e0008017000e003c5fc809505e9009e794863e804700045a382cf1385005e00088cf1256257c007800111de0004100802f0c92177c003863f0a7642544a5400f800e0cdc04c4007800e014c003800f000224444d2858f1671003e007800700022c92007c023000e003c0008a55122226940f880168047001c0118001161a07fc36a4023800e003c0138001004608cc59b4027800210b459b402380020c844888b35134a2c741ae806701160e8c1568fe10726074c30186070cfe18842fc82b91f05003e0008b0c800f0004011800f000e04bc4fa400780020e8c0118007001e07dc01382ad025e2baa013c0010055008e000800f000e3f6401181c504ee2782011c007001e00041d181f70046009c1568ad6804f0e5419440238002164c4a581c502be197448f853b042608b2007c001000e2e3c0008ac11256270c80483950a4e19fc75940078002008c007800715d200044c8812f059e2bac1f48ab28047000400381ef0046003c0038027025e00040ff803113ea08cc29185c312fa275c76e805708be3be43128647005d00c60f78016804f00040078007119e009c015c12f12bd009e2e18001083203ec48f400f8002003c5748007001e07bc000802392ba27cc00bc3a30559003e003800f000207bc4c883a31d4a018400088fd038a2b5c1ae82c2802b16b44f0400f800e000400789f1008a19242ef86470cfe00540bc89e1000202e40e2852b06ba16742c18969085e040a00ac001085a275c23689e0801f07bc1d182ad0002256c1d181ff03de087c32286470c92071433f85df03ba128c041808500d2003c0bc80b912960004295835d090e1674217810311c5003e000872b085a25044a58393021a0c8484a852b06ba03dc19540078002001c4e1892b0b1e2b02003c001174200040038ba300020cdc4e1892b15823f84303862f059e2d1c0008ac11256270c033820b085a0eac17b8a6b1e3612ac11483268017000400c892a800f00044e18b8512562b047f086030cfe11b45c74003898e000a000c0170002001c005800f0046009c26b8199083e00c41878015034226a2013c023040605a424280de8047037c0388007000206640008007012a009c05d80330045009e1c789bc8047037c1cd802307661a6c1118f16801f002c000800701be008c00789dd0332279c4d5802713f5003e00580df07360004003801700460e3c18283b30d3a3a9c4e4800f13f6114c20e845f06ae27e2007c001000e0254011800b0002037c1c7839b002e0c141d989c90d4e178c4d581ef001e089a005c001000e037c00b802b09ae0664005820f009601041c68391097e2ca418781ef009a087a020c0df0002001c26b8199001640f4020842b068600545804041856a037c000813f008601045938be310fe0d92025c0df207a008c6ba804b00862bcc2bf80270b51012e03a8b0e8087083c0038001061e250c0df853b00c2035409a400b800e002c06f8023008608042bd839b004606141cd8023052a2fec0138be48087008c5ca85ab162500ae06f801700560e3c1c68043207a2d4400b8043005600040038111042242ec2b3804b00a205c477586450d210146015804307220e3c06f803309662f42026c6450c9a15541a5404b802e36f401540438056008c0a3402b81be15bc0154033801e0002015c001000e037c011802b008600cc00d804b009a021c05a8305164501360118b7316b207cc23e404b8002001c01580430036037c1cd802303de06e423e8b58806700cc021c04300560804011804b167a2c8c0268b3e8097008c09940438056037c000800f0086008c13884a11605010e100839b004607bc14a81b916e100ae00380010056010c00dc4c70035010e06f802317162d3418284a0803705c408882110a7a02ac067801b014204da015c02b01be0e6c0118b8b174e2ea412b8b128057037c0038001004600ac1a7838907fe007c0968b4c805700ac0118b128057001c00580df0002008c7c48d4b0d361a7c75085df1f5600ac0078b5f0a5616745b8400f800e04440118211003e0efc2e6800e8057001c000802300a2007c2338a1e803f01b408882110a7a13c40088145019a01bc0d24017803e00ac06f839b06be04c41d880170d3500ae00f80df018a010c015401f803e000400380df0332012c00b869b06be361c7c840178046088c00b88c08097008c48b4003874e000a00fc01f0067000404a80068057008c4a88931071a07bc0ac88d4803f00cc01185cd0b3e3b741fb801f040a01640838446803f167c1e48023003e) (ReplayFast.packedGroup 6 0xac7228d05050238c2020c0070236007201fc001082500e679d8db919f238042448d42806b33e46fd827d1bf900c60c68e06805f00040e48b0d038e286a002c00114e62c5c5128baf014e039c00282bb1b8900ae0008b7914e62c5c0778a24805313ec1f785a30792113200fc001217e13642d1851d003d009e0008911038a24aa011c00116f2071458b401f80023cec6dc8dfd1bf633e413e8310803703f41048102802f0ea4044400f80022e145bc8279008d00360008017001a1724007801f002a006c85f8021831a3bda00fc001002e0034007891112ba233c4af83a5003e135c00d8941123e0e5c679401f8002005c4ae8911004624aa00bc0170002003c0888021001b003c003801d001a13a401340178002005c48881c5001e233c014818312be14741d2801f069e006c052848b123d007e000800f119e00a44af83a503061474003801d0b9a256c0908edd084e126449b801f086a37dc48f40298002001c00e83a7001e06644a0821504660034274863f09aa256c0c485570aa2109c22d8937063a0bc417f8e3a802f0004495800f0222005c010c2f502e2124c09c40178002001c00e83a7001e06645c2892b02220854119800d09d218fc26a82e1173e146485f8557084e0c1c22d831d05e238ea007c017004200543648017004200a4017800f00023f64015400f8002005c0108029005e00c40298acf001e2ba2018c001002e0084014802f1fb2172400a8067006207240ba8033800200fa018c001081e128c59c85b917f100be0008ac1161a2e845c289c3174607dc29383971bb60422015c9a513e60f4c4eb40298002005c0108015000e007481790bf0052072c3238ea7005626944f986b113ad00ae000801700420054003801d205e00a485f802f1fb200aa017c00100a62b3c5598ae9072e0fca015c00100ce072c25186450c8e0da431a8ea7031a12a48148e5d1c0e2cdc5b5850303de06040c84029800242fc5868ba1170a2d1c29383971ca500862168001004242fc00b802903061474015802f134a26444d9814313e900be00090bf005e019c0e5840f0c8e2ce45b68635038500be000805315d611dc559402b80022b044e19043168d00a60008021005600a44d2899113660114323863500020a9c4f04029800200ac1198021217e001c00e8017049a031c014831d0002072c3238635006600bc0298ad7054e2aca017c0010396192c2fc86451d423f0c00c8067006200bc04640338002115c5aa402f857a3a3c017403180022cd45b48bdd03de14ac04d402f860e3e0c03e8e2d1c7233bc01282d90b363902015c0010466008485f8007003a005c5c28b9f060e09340638b8f00522de418e82391c590086000802103060f2400b82f50926001c00e802b05d60ffc0ba8039027100ae2498d8d1dae04f409384f70a1a09847e74021800e007411981151b36156c06381b3099e06c4192845b0346052c1ff813b03ce049c0db8ff304c200d418e82ee802f000448888fd125607fc0e2801712ba189c4a54017800224ac48888cf11fa10b44a08017123e01143238635004100a612c846f06a9008600082a71295005e000892b1222071447e81ff03de001c00e80170306257c10e851d0c8a191c1f0867f126e11744a540178002001c00e88fd125607fc48883a9022a156c06380450c8a18b40d984cf03620c9422d81a302960ffc09d810503ce052200ac00105c9003e1cb8328800f003c003800115fa269404383a30a922c3485f805c800f00040078b0d0002003c00389a507460054488801714aa397c3228ea104463ecc7d48061167240043808b370d462c7200bc00700360056000800f122200640038337161a17344d283a3002a026452a40158002085400c8619166a07c472f8ea50c8e0184312863f011e07b4082812b163a3cac17b400f8002005400781f7000e00a401090bf002e135c7e4803104361914111802b0a4e07dc10d8043052100ae000802f1fe22db200bc00f0a4e00040078015004242fc0158017000207dc7e4804100660a4410d8b5500870dc407640418002297c4be8549018500ae0008941123e149c1cb86708043003c2938001000e00a40158015001e164c01081c50082035c13b8001025e2f82020c1c509ae00040fb8041078e278413b8e9903aa3b22020c3a3094e128a018c00112fa0714100862714f900ae0078527005600540078017006207140198001002a003c4eb820104ee2ef2019c47b00ae0f04349402182e6032401085c91c4e04047cb8515088614ca018c00103ee29e40e28397130e165a017c2031ba5005e0008029002a003c0fb801701ae07147428397025e2f3a015c0010052005400781f71282149c1cb80010b2e1ba42f180070036233c47782010db2120c4af802111c500a600a800f0047164c2e781c5009d0056000800f03ee149c00a8ba313861b641ca8b8e802b008c000800f0b260054293892b000e005c53580211436029c0148001171e12a41ae8de0805300045358f210776436423d80571ab90086262821502e603240f28ce302ca15642de81ea802f001c19b8028802b173c005400f801e00540978022802b04bc00080071256270c00085a505ea08442638015038e17fc50d40158002083c2a183a1171e14ac1ae86b8801f00048018007002e003c00a8ba317f227d417a8a91038a))) (q (q (ReplayFast.packedGroup 4 0x142427785070b860fbc00680b90a6e00a4288800f03ca142427d8507003d003e01a80428013000c00284fb0b46001c00e843d00120a4c1aa824101010026003801d000a000c283900a800b000c2c5800d000e00742e683a9000a05f407c8179042a0bc42e582ed0012053c01d4005800e00742e683a90006003405c800f000a00441f7819a80230a4c1f7844107860e14192824d0a6e027a007c01b089d00262c58011022e0bb2002c007003a000c00680b91b7237ec6ff826507de33e46a1819b1b32036401280ad05b23cea001c001001a02e400190bf005e040c07f8407019605e400885030a1a371c12682a30046003c13c81c5008e2c72001c00d0172001c00e8003049a076c1328245000a124418d906320f60b541208194800b17340048179000900260928009064a005a002cdff1c0215d401c4003801a02e4003801d008200b42e1802b0a0614340228043000605cc002404380022de449b89cd1772139c564402b808200b400680b9020600ac0218501008b03a413c8e45050638ba021c001001a010405c81030056038c016859b0086011413c80730246280a022c4f505ba059c1688ed88087000408180d318da3514501402d801a02e42c58007003a17341d4802d02f205f410a840701fe05540a68f290b8100b60008103005a) (ReplayFast.packedGroup 3 0x1600185c90b9e13640068001095206346a68e471a12393c144800501b203ac0598dcc800b004c0da86b71c9216bc72b8405006e1b6c6e683e71c65000e00080031dba001401380090031001600180051dba002623f859f07ee001c00e83c900920e0417940058002000c76e845f001a002c00c803f119e256c10082191c96342c705864b02f217840028937086a0a1c2724005801a167c76e8007003a039435540038002001c00e800307de001485f8027005e00246ec81150b9a141c27d85090b46001c00e800d0172162c07e8cdd0a6e0574192803c80130fbc22280dd0b99001600481db0012000c00284fb0b46)) (q (ReplayFast.packedGroup 1 0x3a4469880791d1200cc28583191d2a0a2401140078002001c00e8005217e000c18085c8800b000c00280010041001600080030b9e001428484a90061) (ReplayFast.packedGroup 0 0x2000c0028027002a12a40c680071ac6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24767 : (runProg 6 (evenMask 217) (s24767,get4 s24767 0) p24767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h74 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u75 := (R u80 (R u76 (R u74 Z592 74) 76) 80)
  have u68 := (R u80 (R u76 (R u74 Z602 74) 76) 80)
  have u92 := (R u80 (R u76 (R u74 Z603 74) 76) 80)
  have u70 := (R u80 (R u78 (R u74 Z708 74) 78) 80)
  have u94 := (R u80 (R u78 (R u74 Z709 74) 78) 80)
  have u110 := (R u80 (R u78 (R u74 Z710 74) 78) 80)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4468 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1556 29),(R Z5320 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z5980 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,(R (R Z7637 u24 24) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z524,(R Z4659 u106 106),Z524,Z524⟩,⟨Z1833,(R Z5492 u106 106),Z1833,Z1833⟩,⟨Z2763,(R (R Z6532 u64 64) u92 92),Z2763,Z2763⟩,⟨Z3710,(R Z7798 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4824 u72 72),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z2043,(R Z5596 u90 90),Z2043,Z2043⟩,⟨Z2880,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2880,Z2880⟩,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R u29 Z1255 29),(R Z5220 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),(R (R Z5718 u96 96) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7117 u24 24) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,Z4254⟩⟩,⟨⟨⟨Z88,(R (R Z4526 u96 96) u106 106),Z88,Z88⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5373,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6068 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3525,(R (R Z7677 u24 24) u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4695 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5514 u90 90) u106 106),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2782,(R Z6576 u108 108),Z2782,Z2782⟩,Z3761⟩,⟨⟨Z1102,(R Z4845 u72 72),Z1102,Z1102⟩,⟨(R u45 Z2084 45),(R Z5623 u90 90),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R Z6857 u68 68),Z2953,Z2953⟩,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z1376,(R (R (R Z5240 u79 79) u90 90) u106 106),Z1376,Z1376⟩,⟨(R u45 Z2394 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7344 u75 75) u92 92),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩,Z4314⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4552 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1735,(R Z5411 u112 112),Z1735,Z1735⟩,⟨Z2664,(R Z6404 u24 24),Z2664,Z2664⟩,⟨Z3591,(R Z7709 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z957,(R (R (R Z4771 u72 72) u79 79) u90 90),Z957,Z957⟩,⟨Z1943,(R (R Z5537 u96 96) u112 112),Z1943,Z1943⟩,⟨(R u103 Z2819 103),(R Z6648 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3821⟩,⟨⟨Z1160,(R (R Z4871 u72 72) u112 112),Z1160,Z1160⟩,⟨Z2205,(R Z5653 u96 96),Z2205,Z2205⟩,⟨(R u60 Z3004 60),(R Z6966 u70 70),(R u60 Z3004 60),(R u60 Z3004 60)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u60 Z1420 60),(R (R Z5262 u79 79) u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2507 113),(R Z5800 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z7509 u24 24),Z3263,Z3263⟩,(R Z4370 u90 90)⟩⟩,⟨⟨⟨Z300,(R Z4602 u112 112),Z300,Z300⟩,⟨(R u103 Z1809 103),Z5450,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2736,(R Z6464 u24 24),Z2736,Z2736⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩,⟨⟨Z997,(R Z4793 u72 72),Z997,Z997⟩,⟨(R u103 Z2012 103),Z5573,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6770 u68 68) u75 75),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3875⟩,⟨⟨Z1193,(R Z4899 u72 72),Z1193,Z1193⟩,⟨Z2253,(R Z5693 u112 112),Z2253,Z2253⟩,⟨(R Z3048 u124 124),(R (R Z7030 u64 64) u70 70),(R Z3048 u124 124),(R Z3048 u124 124)⟩,(R (R Z4227 u79 79) u106 106)⟩,⟨⟨(R u93 Z1489 93),(R (R (R Z5293 u79 79) u106 106) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),(R (R Z5846 u106 106) u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,(R Z7549 u108 108),Z3335,Z3335⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4486 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1566 29),(R (R Z5341 u90 90) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),(R Z5996 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R (R Z7641 u24 24) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R Z536 u12 12),(R Z4671 u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1838,Z5497,Z1838,Z1838⟩,⟨Z2770,Z6539,Z2770,Z2770⟩,⟨Z3719,(R Z7816 u64 64),Z3719,Z3719⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4828 u72 72) u90 90),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2047,(R (R (R Z5601 u90 90) u96 96) u106 106),Z2047,Z2047⟩,⟨Z2884,(R (R Z6836 u68 68) u92 92),Z2884,Z2884⟩,(R Z3994 u72 72)⟩,⟨⟨(R (R Z1304 u73 73) u90 90),(R (R Z5224 u79 79) u96 96),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u109 Z2325 109),(R Z5723 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7157 u64 64) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4531 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5383 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6092 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R (R Z7687 u24 24) u64 64),Z3531,Z3531⟩⟩,⟨⟨Z900,(R Z4704 u112 112),Z900,Z900⟩,⟨(R Z1894 u39 39),(R Z5519 u90 90),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2786,Z6596,Z2786,Z2786⟩,Z3767⟩,⟨⟨(R Z1118 u24 24),(R (R Z4853 u72 72) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2150,(R (R Z5636 u90 90) u106 106),Z2150,Z2150⟩,⟨(R u60 Z2961 60),(R Z6869 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1401,(R (R Z5245 u79 79) u90 90),Z1401,Z1401⟩,⟨(R u109 Z2420 109),(R Z5752 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),(R (R Z7370 u75 75) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4568,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1761 u66 66),Z5429,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2676 u124 124),Z6420,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3616,(R (R Z7716 u92 92) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z967,(R (R Z4775 u72 72) u79 79),Z967,Z967⟩,⟨Z1948,(R Z5546 u112 112),Z1948,Z1948⟩,⟨(R u103 Z2827 103),Z6668,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3827⟩,⟨⟨(R Z1170 u24 24),(R (R Z4883 u72 72) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2212,(R Z5659 u96 96),Z2212,Z2212⟩,⟨(R u60 Z3009 60),(R (R (R Z6981 u24 24) u64 64) u70 70),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4198 u79 79)⟩,⟨⟨(R u60 Z1431 60),(R (R Z5267 u79 79) u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2512 113),Z5805,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7516 u92 92),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,(R Z4380 u96 96)⟩⟩,⟨⟨⟨Z314,Z4608,Z314,Z314⟩,⟨Z1820,(R Z5458 u96 96),Z1820,Z1820⟩,⟨Z2745,(R Z6484 u24 24),Z2745,Z2745⟩,⟨Z3665,(R Z7741 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z1004,(R (R Z4802 u72 72) u96 96),Z1004,Z1004⟩,⟨(R u103 Z2019 103),(R Z5579 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2868,(R Z6800 u68 68),Z2868,Z2868⟩,Z3879⟩,⟨⟨Z1198,(R (R Z5203 u79 79) u112 112),Z1198,Z1198⟩,⟨(R u45 Z2297 45),(R Z5698 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),(R (R Z7057 u75 75) u92 92),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4232 u79 79)⟩,⟨⟨(R u93 Z1495 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R Z5853 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,(R (R Z7567 u24 24) u92 92),Z3352,Z3352⟩,(R (R Z4427 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4498,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u93 Z1590 93),Z5353,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z6012 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R (R Z7659 u24 24) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z748 u16 16),(R Z4675 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1845,(R Z5502 u112 112),Z1845,Z1845⟩,⟨Z2774,(R Z6544 u108 108),Z2774,Z2774⟩,⟨Z3735,(R (R Z7831 u64 64) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4833 u72 72) u90 90) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2051 u39 39),(R (R Z5606 u90 90) u96 96),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2921 113),(R (R Z6841 u68 68) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1329,(R (R Z5230 u79 79) u112 112),Z1329,Z1329⟩,⟨(R u45 Z2332 45),(R (R Z5734 u96 96) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7312 u75 75),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4536 u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5389,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2633 60),Z6136,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3542,(R Z7691 u92 92),Z3542,Z3542⟩⟩,⟨⟨Z922,Z4714,Z922,Z922⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5526,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2792,Z6612,Z2792,Z2792⟩,Z3787⟩,⟨⟨Z1128,(R (R Z4858 u72 72) u96 96),Z1128,Z1128⟩,⟨(R Z2160 u10 10),(R Z5641 u90 90),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6882 u64 64) u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R (R Z1409 u75 75) u92 92),(R Z5252 u79 79),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5757,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3244,(R Z7490 u92 92),Z3244,Z3244⟩,Z4346⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4582,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R Z1787 u39 39),(R (R Z5436 u90 90) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2680 u124 124),Z6436,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3620,(R (R Z7722 u64 64) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z984,(R (R Z4780 u72 72) u79 79),Z984,Z984⟩,⟨(R Z1971 u110 110),Z5555,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2831,Z6692,Z2831,Z2831⟩,Z3854⟩,⟨⟨Z1179,(R (R Z4888 u72 72) u106 106),Z1179,Z1179⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5673 u106 106),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3037,(R (R Z6994 u70 70) u108 108),Z3037,Z3037⟩,(R Z4206 u79 79)⟩,⟨⟨(R u29 Z1471 29),(R Z5276 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2516 113),Z5812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,Z7523,Z3319,Z3319⟩,(R Z4393 u106 106)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),Z4618,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1825,(R Z5463 u96 96),Z1825,Z1825⟩,⟨Z2749,(R Z6496 u92 92),Z2749,Z2749⟩,⟨Z3674,(R Z7749 u108 108),Z3674,Z3674⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4812 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z2025 103),Z5586,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2872,(R (R Z6807 u68 68) u92 92),Z2872,Z2872⟩,Z3883⟩,⟨⟨Z1231,(R Z5210 u79 79),Z1231,Z1231⟩,⟨(R u45 Z2301 45),Z5704,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3061 60),(R Z7062 u75 75),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4238 u79 79)⟩,⟨⟨(R u29 Z1502 29),(R (R Z5303 u79 79) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),Z5859,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3378,(R Z7582 u92 92),Z3378,Z3378⟩,(R Z4447 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4513 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5367 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2602 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3503,(R (R Z7668 u24 24) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4686,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1865 u108 108),(R Z5509 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z6560,Z2778,Z2778⟩,⟨Z3756,Z7846,Z3756,Z3756⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2062 103),(R (R Z5618 u90 90) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2934 113),(R (R Z6849 u68 68) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z1368,(R (R Z5235 u79 79) u90 90),Z1368,Z1368⟩,⟨Z2382,(R Z5739 u96 96),Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R (R (R Z7332 u24 24) u75 75) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4547 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1723,(R Z5402 u106 106),Z1723,Z1723⟩,⟨(R u60 Z2648 60),(R Z6260 u75 75),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3572,(R (R Z7705 u92 92) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),Z4732,(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,⟨Z1931,(R Z5532 u96 96),Z1931,Z1931⟩,⟨Z2805,(R Z6632 u108 108),Z2805,Z2805⟩,Z3801⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z4864 u72 72),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2193,(R (R Z5646 u90 90) u112 112),Z2193,Z2193⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z6951 u70 70),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,(R Z4043 u72 72)⟩,⟨⟨Z1414,(R Z5257 u79 79),Z1414,Z1414⟩,⟨(R u49 Z2490 49),(R Z5782 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,(R (R Z7501 u24 24) u92 92),Z3258,Z3258⟩,Z4356⟩⟩,⟨⟨⟨Z270,(R Z4595 u106 106),Z270,Z270⟩,⟨(R u103 Z1796 103),(R Z5441 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),(R (R Z6451 u24 24) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3639,(R (R Z7729 u64 64) u92 92),Z3639,Z3639⟩⟩,⟨⟨Z989,(R (R Z4788 u72 72) u96 96),Z989,Z989⟩,⟨(R (R Z1976 u70 70) u110 110),(R Z5568 u106 106),(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨Z2840,(R Z6712 u64 64),Z2840,Z2840⟩,Z3866⟩,⟨⟨Z1183,(R Z4893 u72 72),Z1183,Z1183⟩,⟨(R Z2241 u75 75),Z5679,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3043,(R (R (R Z7021 u64 64) u70 70) u108 108),Z3043,Z3043⟩,(R Z4216 u79 79)⟩,⟨⟨(R u29 Z1475 29),(R Z5281 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2521 113),(R Z5841 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,Z7542,Z3327,Z3327⟩,(R Z4403 u112 112)⟩⟩,⟨⟨⟨Z366,(R (R Z4654 u106 106) u112 112),Z366,Z366⟩,⟨Z1829,(R Z5476 u112 112),Z1829,Z1829⟩,⟨Z2753,(R Z6520 u92 92),Z2753,Z2753⟩,⟨Z3690,(R Z7776 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z1022,(R (R Z4819 u72 72) u106 106),Z1022,Z1022⟩,⟨(R u103 Z2029 103),(R (R Z5591 u90 90) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2876,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2876,Z2876⟩,(R Z3955 u112 112)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R Z5215 u79 79) u106 106),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u45 Z2305 45),(R (R Z5712 u96 96) u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3068 60),Z7099,(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R Z4248 u79 79)⟩,⟨⟨(R u29 Z1509 29),(R Z5309 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R Z5868 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7631 u64 64),Z3395,Z3395⟩,(R Z4454 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4470 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1557 29),(R Z5322 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,(R (R Z5984 u24 24) u68 68),Z2575,Z2575⟩,⟨Z3462,(R (R Z7638 u24 24) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z525,(R Z4666 u106 106),Z525,Z525⟩,⟨Z1834,(R Z5493 u106 106),Z1834,Z1834⟩,⟨Z2764,Z6533,Z2764,Z2764⟩,⟨Z3713,(R (R Z7802 u64 64) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4825 u72 72),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z2044,(R Z5597 u90 90),Z2044,Z2044⟩,⟨Z2881,(R (R (R Z6832 u68 68) u92 92) u108 108),Z2881,Z2881⟩,(R Z3986 u72 72)⟩,⟨⟨(R u29 Z1260 29),(R Z5221 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2320 109),(R Z5719 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7121 u92 92) u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4527 u96 96) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5375 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z6072 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,(R Z7680 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4696 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5515 u90 90),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2783,Z6580,Z2783,Z2783⟩,Z3762⟩,⟨⟨Z1114,(R (R Z4849 u72 72) u96 96),Z1114,Z1114⟩,⟨(R u45 Z2090 45),(R Z5624 u90 90),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2956,(R (R Z6862 u64 64) u68 68),Z2956,Z2956⟩,(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z1380,(R (R Z5241 u79 79) u90 90),Z1380,Z1380⟩,⟨(R u45 Z2395 45),(R (R Z5746 u96 96) u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7345 u75 75) u92 92),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩,Z4316⟩⟩,⟨⟨⟨Z164,Z4556,Z164,Z164⟩,⟨Z1736,(R Z5418 u90 90),Z1736,Z1736⟩,⟨Z2667,(R Z6408 u92 92),Z2667,Z2667⟩,⟨Z3613,(R (R Z7711 u64 64) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z958,(R (R Z4772 u72 72) u79 79),Z958,Z958⟩,⟨Z1945,(R Z5538 u96 96),Z1945,Z1945⟩,⟨(R u103 Z2821 103),(R (R Z6652 u64 64) u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3823⟩,⟨⟨Z1161,(R Z4872 u72 72),Z1161,Z1161⟩,⟨Z2209,(R (R Z5656 u96 96) u106 106),Z2209,Z2209⟩,⟨(R u60 Z3005 60),(R (R (R Z6971 u24 24) u70 70) u92 92),(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4190 u79 79)⟩,⟨⟨Z1424,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2508 113),(R Z5801 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3292,(R (R Z7511 u24 24) u64 64),Z3292,Z3292⟩,Z4374⟩⟩,⟨⟨⟨Z302,(R Z4603 u112 112),Z302,Z302⟩,⟨Z1815,(R Z5454 u96 96),Z1815,Z1815⟩,⟨Z2737,(R (R Z6468 u24 24) u108 108),Z2737,Z2737⟩,⟨Z3649,(R Z7734 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z998,(R (R Z4794 u72 72) u112 112),Z998,Z998⟩,⟨(R u103 Z2013 103),Z5575,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6793 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3876⟩,⟨⟨Z1195,(R Z4903 u72 72),Z1195,Z1195⟩,⟨(R u60 Z2254 60),Z5694,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3049 u124 124),(R (R Z7035 u64 64) u70 70),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4228 u79 79) u106 106)⟩,⟨⟨(R u93 Z1490 93),(R (R Z5294 u79 79) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2527 49),(R Z5848 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R (R Z7551 u64 64) u108 108),Z3339,Z3339⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4490,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1567 29),(R (R Z5345 u90 90) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R Z6000 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4672 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1839,Z5498,Z1839,Z1839⟩,⟨Z2771,Z6540,Z2771,Z2771⟩,⟨Z3722,(R Z7825 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4829 u72 72) u90 90),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2048,(R (R Z5602 u90 90) u96 96),Z2048,Z2048⟩,⟨Z2885,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2885,Z2885⟩,(R Z3996 u72 72)⟩,⟨⟨Z1316,(R Z5226 u79 79),Z1316,Z1316⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5724 u96 96),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7162 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4532 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5384,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6096 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3534,(R Z7688 u92 92),Z3534,Z3534⟩⟩,⟨⟨Z901,(R Z4706 u112 112),Z901,Z901⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5520 u90 90),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R Z6600 u64 64),Z2787,Z2787⟩,Z3769⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z4854 u72 72) u96 96) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2157,(R (R Z5637 u90 90) u106 106),Z2157,Z2157⟩,⟨(R u60 Z2962 60),(R (R Z6873 u64 64) u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z1404,(R (R Z5246 u79 79) u90 90),Z1404,Z1404⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5754 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3235 u64 64),(R Z7371 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4571 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z5431 u90 90),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2677,(R Z6424 u108 108),Z2677,Z2677⟩,⟨Z3617,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z970,(R (R (R Z4777 u72 72) u79 79) u106 106),Z970,Z970⟩,⟨Z1950,(R Z5552 u106 106),Z1950,Z1950⟩,⟨Z2828,(R Z6672 u64 64),Z2828,Z2828⟩,Z3829⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z4884 u72 72) u106 106) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2229,(R Z5661 u96 96),Z2229,Z2229⟩,⟨Z3011,(R (R (R Z6985 u70 70) u92 92) u108 108),Z3011,Z3011⟩,(R Z4200 u79 79)⟩,⟨⟨(R u29 Z1468 29),(R (R Z5270 u79 79) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),Z5806,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7517 u92 92),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩,Z4382⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4614,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1821,(R (R Z5459 u96 96) u112 112),Z1821,Z1821⟩,⟨Z2746,(R Z6488 u24 24),Z2746,Z2746⟩,⟨Z3668,Z7742,Z3668,Z3668⟩⟩,⟨⟨Z1005,(R (R Z4806 u72 72) u106 106),Z1005,Z1005⟩,⟨(R u103 Z2021 103),(R Z5580 u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2869,(R Z6801 u68 68),Z2869,Z2869⟩,Z3880⟩,⟨⟨Z1199,(R Z5204 u79 79),Z1199,Z1199⟩,⟨(R u45 Z2298 45),(R Z5700 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),(R Z7059 u75 75),(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u93 Z1497 93),(R Z5299 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),(R Z5855 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R Z7572 u24 24),Z3357,Z3357⟩,(R Z4434 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1592 93),Z5354,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R Z6016 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3498,(R Z7661 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z830,(R Z4676 u112 112),Z830,Z830⟩,⟨Z1847,Z5504,Z1847,Z1847⟩,⟨Z2775,Z6548,Z2775,Z2775⟩,⟨Z3737,Z7835,Z3737,Z3737⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4834 u72 72) u90 90),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2053 u39 39),(R (R Z5607 u90 90) u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2927 113),(R Z6842 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4003 u72 72)⟩,⟨⟨(R Z1330 u10 10),(R Z5231 u79 79),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u45 Z2334 45),(R (R Z5736 u96 96) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R (R Z7320 u24 24) u75 75),Z3158,Z3158⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4538 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5397 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2639 60),(R Z6244 u75 75),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3563,(R Z7694 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),Z4718,(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5527 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2794,Z6616,Z2794,Z2794⟩,Z3793⟩,⟨⟨Z1134,(R Z4859 u72 72),Z1134,Z1134⟩,⟨(R Z2161 u10 10),(R Z5642 u90 90),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z6889 u24 24) u70 70),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩,(R Z4034 u72 72)⟩,⟨⟨(R (R Z1410 u75 75) u92 92),(R (R Z5253 u79 79) u112 112),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5772 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3246,Z7493,Z3246,Z3246⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨Z250,Z4584,Z250,Z250⟩,⟨(R Z1788 u39 39),(R Z5437 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,(R Z7725 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z985,(R (R Z4782 u72 72) u79 79),Z985,Z985⟩,⟨(R (R Z1972 u70 70) u110 110),Z5558,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u103 Z2832 103),Z6696,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3860⟩,⟨⟨Z1180,(R (R Z4889 u72 72) u112 112),Z1180,Z1180⟩,⟨(R (R Z2238 u75 75) u108 108),Z5674,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3038,(R (R Z7009 u70 70) u108 108),Z3038,Z3038⟩,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨(R u29 Z1472 29),(R (R Z5278 u79 79) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),Z5813,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7531,Z3320,Z3320⟩,Z4398⟩⟩,⟨⟨⟨Z354,Z4620,Z354,Z354⟩,⟨Z1826,(R Z5468 u112 112),Z1826,Z1826⟩,⟨Z2750,(R Z6500 u92 92),Z2750,Z2750⟩,⟨Z3675,(R (R Z7753 u64 64) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4813 u72 72) u90 90),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z2026 103),(R (R Z5587 u90 90) u96 96),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2873,(R Z6809 u68 68),Z2873,Z2873⟩,Z3885⟩,⟨⟨Z1234,(R (R Z5211 u79 79) u96 96),Z1234,Z1234⟩,⟨(R u45 Z2302 45),Z5707,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3062 60),Z7087,(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R Z4239 u79 79)⟩,⟨⟨(R u29 Z1504 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),Z5862,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3380,(R (R Z7587 u64 64) u92 92),Z3380,Z3380⟩,(R (R Z4450 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4516 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5368 u96 96) u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6052 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,(R (R Z7669 u24 24) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4690,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5510 u90 90) u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2779,Z6564,Z2779,Z2779⟩,⟨Z3758,(R Z7848 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z1091,(R (R Z4842 u72 72) u106 106),Z1091,Z1091⟩,⟨Z2068,(R Z5619 u90 90),Z2068,Z2068⟩,⟨(R u113 Z2939 113),(R Z6850 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4014 u72 72)⟩,⟨⟨Z1369,(R (R (R Z5236 u79 79) u90 90) u96 96),Z1369,Z1369⟩,⟨(R u45 Z2383 45),(R Z5741 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3195,(R (R Z7334 u24 24) u75 75),Z3195,Z3195⟩,Z4306⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4548 u96 96),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1729,(R Z5403 u112 112),Z1729,Z1729⟩,⟨Z2651,(R (R Z6268 u75 75) u108 108),Z2651,Z2651⟩,⟨Z3575,(R Z7706 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z936,(R (R Z4768 u72 72) u79 79),Z936,Z936⟩,⟨Z1936,(R Z5533 u96 96),Z1936,Z1936⟩,⟨(R Z2810 u39 39),(R Z6636 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3813⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z4867 u72 72),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2197,(R Z5648 u90 90),Z2197,Z2197⟩,⟨Z2999,(R Z6954 u70 70),Z2999,Z2999⟩,(R Z4044 u72 72)⟩,⟨⟨Z1415,(R (R Z5258 u79 79) u96 96),Z1415,Z1415⟩,⟨(R u49 Z2494 49),(R Z5796 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3259,(R Z7504 u24 24),Z3259,Z3259⟩,Z4362⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z4596 u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1799,(R Z5442 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3642,(R Z7730 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z991,(R Z4789 u72 72),Z991,Z991⟩,⟨(R u103 Z2009 103),(R Z5570 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2841,(R (R (R Z6719 u24 24) u68 68) u70 70),Z2841,Z2841⟩,Z3868⟩,⟨⟨Z1184,(R (R Z4894 u72 72) u112 112),Z1184,Z1184⟩,⟨Z2243,(R (R Z5688 u106 106) u112 112),Z2243,Z2243⟩,⟨Z3044,(R Z7022 u70 70),Z3044,Z3044⟩,(R Z4218 u79 79)⟩,⟨⟨(R u29 Z1476 29),(R Z5283 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2522,(R Z5842 u106 106),Z2522,Z2522⟩,⟨Z3329,Z7543,Z3329,Z3329⟩,Z4406⟩⟩,⟨⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4655 u106 106) u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1830,(R Z5488 u106 106),Z1830,Z1830⟩,⟨Z2754,(R Z6524 u92 92),Z2754,Z2754⟩,⟨Z3691,(R (R Z7781 u64 64) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z1028,(R Z4820 u72 72),Z1028,Z1028⟩,⟨Z2030,(R Z5592 u90 90),Z2030,Z2030⟩,⟨Z2877,(R (R Z6821 u24 24) u68 68),Z2877,Z2877⟩,Z3959⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R Z5216 u79 79),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u45 Z2306 45),(R Z5713 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3072 60),(R Z7106 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R Z4250 u79 79)⟩,⟨⟨Z1553,(R Z5312 u79 79),Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z5871,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3424,(R (R Z7633 u24 24) u92 92),Z3424,Z3424⟩,(R Z4462 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4471 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1564 29),(R Z5333 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),(R (R Z5988 u68 68) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R (R Z7639 u24 24) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z530,(R Z4667 u106 106),Z530,Z530⟩,⟨Z1835,(R Z5494 u112 112),Z1835,Z1835⟩,⟨Z2768,Z6535,Z2768,Z2768⟩,⟨Z3716,Z7810,Z3716,Z3716⟩⟩,⟨⟨Z1042,(R (R Z4826 u72 72) u90 90),Z1042,Z1042⟩,⟨Z2045,(R (R Z5598 u90 90) u96 96),Z2045,Z2045⟩,⟨Z2882,(R (R Z6833 u68 68) u92 92),Z2882,Z2882⟩,(R Z3990 u72 72)⟩,⟨⟨(R u29 Z1261 29),(R (R Z5222 u79 79) u90 90),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2322 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7126 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4528 u96 96) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1659,(R Z5377 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R Z6080 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,(R (R Z7681 u24 24) u64 64),Z3528,Z3528⟩⟩,⟨⟨Z883,(R Z4702 u112 112),Z883,Z883⟩,⟨Z1871,(R (R Z5516 u90 90) u112 112),Z1871,Z1871⟩,⟨Z2784,Z6584,Z2784,Z2784⟩,Z3763⟩,⟨⟨(R Z1116 u24 24),(R (R Z4850 u72 72) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z5633 u90 90) u106 106) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),(R (R Z6863 u68 68) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4025 u72 72)⟩,⟨⟨Z1382,(R (R (R Z5242 u79 79) u90 90) u112 112),Z1382,Z1382⟩,⟨(R u45 Z2398 45),(R Z5748 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R (R Z7363 u75 75) u108 108),Z3211,Z3211⟩,(R Z4318 u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4563 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1750,(R Z5420 u96 96),Z1750,Z1750⟩,⟨Z2673,Z6412,Z2673,Z2673⟩,⟨Z3614,(R (R Z7712 u92 92) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z959,(R (R (R Z4773 u72 72) u79 79) u96 96),Z959,Z959⟩,⟨Z1946,(R Z5540 u96 96),Z1946,Z1946⟩,⟨Z2822,Z6656,Z2822,Z2822⟩,Z3824⟩,⟨⟨Z1167,(R Z4874 u72 72),Z1167,Z1167⟩,⟨Z2210,(R Z5657 u96 96),Z2210,Z2210⟩,⟨(R u60 Z3006 60),(R (R Z6974 u24 24) u70 70),(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4194 u79 79)⟩,⟨⟨(R u60 Z1426 60),(R (R Z5264 u79 79) u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2509 113),(R Z5802 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7512 u92 92),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨Z305,(R Z4604 u112 112),Z305,Z305⟩,⟨Z1818,(R Z5455 u96 96),Z1818,Z1818⟩,⟨Z2742,(R Z6472 u24 24),Z2742,Z2742⟩,⟨Z3651,Z7735,Z3651,Z3651⟩⟩,⟨⟨Z999,(R Z4798 u72 72),Z999,Z999⟩,⟨(R u103 Z2015 103),Z5576,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6795 u68 68) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3877⟩,⟨⟨Z1196,(R (R Z5195 u79 79) u90 90),Z1196,Z1196⟩,⟨(R u60 Z2256 60),Z5696,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3050 u124 124),(R Z7055 u75 75),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4230 u79 79)⟩,⟨⟨(R u93 Z1492 93),(R (R Z5296 u79 79) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z5849 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,Z7552,Z3341,Z3341⟩,(R Z4422 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4492,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1568 29),(R (R Z5347 u90 90) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R (R Z6004 u68 68) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7644 u24 24),Z3488,Z3488⟩⟩,⟨⟨(R Z745 u16 16),(R Z4673 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1840,(R Z5499 u112 112),Z1840,Z1840⟩,⟨Z2772,(R Z6541 u108 108),Z2772,Z2772⟩,⟨Z3724,(R (R Z7826 u64 64) u108 108),Z3724,Z3724⟩⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z4831 u72 72) u90 90) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2049,(R (R (R Z5603 u90 90) u96 96) u112 112),Z2049,Z2049⟩,⟨Z2886,(R Z6839 u68 68),Z2886,Z2886⟩,(R (R Z3997 u72 72) u90 90)⟩,⟨⟨Z1322,(R (R Z5228 u79 79) u106 106),Z1322,Z1322⟩,⟨(R u45 Z2330 45),(R (R Z5732 u96 96) u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7165,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4534 u96 96) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5386,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2626,(R Z6124 u24 24),Z2626,Z2626⟩,⟨Z3536,(R Z7689 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z906,(R Z4707 u112 112),Z906,Z906⟩,⟨(R u109 Z1905 109),(R Z5521 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2789,(R Z6604 u108 108),Z2789,Z2789⟩,Z3773⟩,⟨⟨(R Z1121 u24 24),(R (R Z4855 u72 72) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2158 u10 10),(R (R Z5638 u90 90) u112 112),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2964,(R Z6876 u68 68),Z2964,Z2964⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R (R Z1407 u75 75) u92 92),(R (R Z5247 u79 79) u96 96),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R Z2456 u64 64),Z5755,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3237,(R Z7390 u75 75),Z3237,Z3237⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4574,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z5432 u90 90) u96 96),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R Z2678 u124 124),Z6428,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3618,(R Z7718 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z979,(R (R Z4778 u72 72) u79 79),Z979,Z979⟩,⟨Z1953,Z5553,Z1953,Z1953⟩,⟨(R u103 Z2829 103),Z6680,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3830⟩,⟨⟨Z1175,(R (R Z4885 u72 72) u106 106),Z1175,Z1175⟩,⟨Z2232,(R Z5662 u96 96),Z2232,Z2232⟩,⟨Z3016,(R (R Z6989 u70 70) u92 92),Z3016,Z3016⟩,(R (R Z4202 u79 79) u90 90)⟩,⟨⟨(R u29 Z1469 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2514 113),(R Z5809 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7519 u92 92),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,Z4386⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4615,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1822,(R Z5460 u96 96),Z1822,Z1822⟩,⟨Z2747,(R (R Z6489 u24 24) u64 64),Z2747,Z2747⟩,⟨Z3670,(R Z7747 u64 64),Z3670,Z3670⟩⟩,⟨⟨Z1009,(R Z4807 u72 72),Z1009,Z1009⟩,⟨(R u103 Z2022 103),Z5582,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2870,(R (R Z6805 u64 64) u68 68),Z2870,Z2870⟩,Z3881⟩,⟨⟨Z1200,(R Z5208 u79 79),Z1200,Z1200⟩,⟨(R u45 Z2299 45),(R Z5701 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),(R Z7060 u75 75),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z5301 u79 79),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u49 Z2532 49),(R Z5856 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R Z7576 u24 24),Z3359,Z3359⟩,(R (R Z4442 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1594 93),(R Z5358 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),(R Z6020 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3500,(R (R Z7666 u24 24) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4678,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5505,Z1850,Z1850⟩,⟨Z2776,Z6552,Z2776,Z2776⟩,⟨Z3739,(R Z7841 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4836 u72 72) u90 90),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2057 103),(R (R Z5610 u90 90) u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2928 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4005 u72 72) u96 96)⟩,⟨⟨(R Z1333 u10 10),(R Z5233 u79 79),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u45 Z2335 45),(R (R Z5737 u96 96) u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3180 u64 64),(R Z7323 u75 75),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4539 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2645 60),(R (R Z6248 u24 24) u75 75),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3564,(R (R Z7696 u64 64) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R Z932 u66 66),Z4730,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1924,Z5530,Z1924,Z1924⟩,⟨Z2796,Z6620,Z2796,Z2796⟩,Z3794⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R Z4861 u72 72) u106 106),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z2162 u10 10),(R (R Z5643 u90 90) u112 112),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R (R Z2995 u90 90) u106 106) u124 124),(R (R (R Z6920 u24 24) u70 70) u75 75),(R (R (R Z2995 u90 90) u106 106) u124 124),(R (R (R Z2995 u90 90) u106 106) u124 124)⟩,(R Z4035 u72 72)⟩,⟨⟨(R (R Z1411 u75 75) u92 92),(R Z5254 u79 79),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5773 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3247,Z7495,Z3247,Z3247⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z251,Z4588,Z251,Z251⟩,⟨Z1789,(R (R Z5438 u90 90) u112 112),Z1789,Z1789⟩,⟨(R u49 Z2693 49),Z6444,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3633,(R (R Z7726 u64 64) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z986,(R (R Z4783 u72 72) u79 79),Z986,Z986⟩,⟨(R (R Z1974 u70 70) u110 110),(R Z5566 u106 106),(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨(R u103 Z2833 103),Z6704,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3861⟩,⟨⟨Z1181,(R Z4890 u72 72),Z1181,Z1181⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5675 u112 112),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3041,(R (R Z7015 u64 64) u70 70),Z3041,Z3041⟩,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨(R u29 Z1473 29),(R Z5279 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),(R (R Z5838 u106 106) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,(R Z7539 u108 108),Z3323,Z3323⟩,Z4400⟩⟩,⟨⟨⟨Z357,(R Z4651 u106 106),Z357,Z357⟩,⟨Z1827,(R Z5474 u106 106),Z1827,Z1827⟩,⟨Z2751,(R (R Z6508 u92 92) u108 108),Z2751,Z2751⟩,⟨Z3679,Z7761,Z3679,Z3679⟩⟩,⟨⟨Z1016,(R (R Z4815 u72 72) u96 96),Z1016,Z1016⟩,⟨(R u103 Z2027 103),(R Z5588 u90 90),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2874,(R Z6812 u68 68),Z2874,Z2874⟩,Z3886⟩,⟨⟨Z1240,(R Z5212 u79 79),Z1240,Z1240⟩,⟨(R u45 Z2303 45),(R Z5708 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3066 60),(R Z7094 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4246 u79 79)⟩,⟨⟨(R u29 Z1505 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),(R Z5864 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,(R Z7611 u64 64),Z3382,Z3382⟩,(R (R Z4451 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4518 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5371 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z6056 u24 24) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,(R (R Z7670 u24 24) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1867 u68 68),(R Z5511 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2780,(R Z6568 u64 64),Z2780,Z2780⟩,⟨Z3759,(R Z7850 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z1095,(R Z4843 u72 72),Z1095,Z1095⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5620 u90 90) u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2946,(R (R Z6855 u64 64) u68 68),Z2946,Z2946⟩,(R Z4015 u72 72)⟩,⟨⟨Z1370,(R (R Z5237 u79 79) u90 90),Z1370,Z1370⟩,⟨(R u45 Z2385 45),(R Z5742 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3206 u94 94),(R (R Z7335 u24 24) u75 75),(R Z3206 u94 94),(R Z3206 u94 94)⟩,Z4308⟩⟩,⟨⟨⟨Z160,(R Z4550 u96 96),Z160,Z160⟩,⟨Z1730,(R Z5408 u112 112),Z1730,Z1730⟩,⟨Z2660,(R Z6288 u75 75),Z2660,Z2660⟩,⟨Z3579,(R Z7707 u92 92),Z3579,Z3579⟩⟩,⟨⟨Z941,(R (R Z4769 u72 72) u79 79),Z941,Z941⟩,⟨Z1937,(R (R Z5535 u96 96) u106 106),Z1937,Z1937⟩,⟨(R Z2813 u39 39),(R Z6640 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3818⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R Z4869 u72 72) u106 106),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2198,(R Z5649 u90 90),Z2198,Z2198⟩,⟨(R u60 Z3000 60),(R (R Z6959 u24 24) u70 70),(R u60 Z3000 60),(R u60 Z3000 60)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u60 Z1417 60),(R (R Z5259 u79 79) u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2505 49),(R (R Z5797 u106 106) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3260,(R (R Z7505 u24 24) u108 108),Z3260,Z3260⟩,Z4366⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4597,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1800,(R Z5443 u96 96),Z1800,Z1800⟩,⟨Z2731,(R Z6456 u24 24),Z2731,Z2731⟩,⟨Z3644,(R (R Z7731 u64 64) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z992,(R Z4790 u72 72),Z992,Z992⟩,⟨(R u103 Z2010 103),(R Z5571 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2843,(R (R Z6736 u24 24) u68 68),Z2843,Z2843⟩,Z3873⟩,⟨⟨Z1186,(R (R Z4896 u72 72) u112 112),Z1186,Z1186⟩,⟨(R u60 Z2245 60),(R Z5689 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3046 u124 124),(R Z7028 u70 70),(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4220 u79 79)⟩,⟨⟨(R u29 Z1477 29),(R Z5284 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,Z7544,Z3331,Z3331⟩,Z4414⟩⟩,⟨⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4656 u106 106) u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1831,(R (R Z5489 u106 106) u112 112),Z1831,Z1831⟩,⟨Z2757,(R Z6528 u92 92),Z2757,Z2757⟩,⟨Z3707,Z7789,Z3707,Z3707⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z4821 u72 72) u112 112),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z2041,(R (R Z5593 u90 90) u112 112),Z2041,Z2041⟩,⟨Z2878,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2878,Z2878⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R Z5217 u79 79) u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u45 Z2312 45),(R Z5715 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7107 u24 24) u92 92),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R Z4251 u79 79)⟩,⟨⟨(R u29 Z1554 29),(R Z5314 u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R (R Z5956 u68 68) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,(R (R Z7635 u24 24) u92 92),Z3427,Z3427⟩,(R Z4463 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4478,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1565 29),(R Z5335 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R Z5992 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3464,(R (R Z7640 u24 24) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z531,(R Z4670 u106 106),Z531,Z531⟩,⟨Z1836,Z5495,Z1836,Z1836⟩,⟨Z2769,Z6536,Z2769,Z2769⟩,⟨Z3718,(R Z7811 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4827 u72 72) u90 90) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2046,(R (R Z5599 u90 90) u96 96),Z2046,Z2046⟩,⟨Z2883,(R (R Z6834 u68 68) u92 92),Z2883,Z2883⟩,(R Z3992 u72 72)⟩,⟨⟨(R u93 Z1293 93),(R Z5223 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),(R Z5721 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7127 u64 64) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4530 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5378,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6084 u70 70),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3530,(R (R Z7686 u24 24) u64 64),Z3530,Z3530⟩⟩,⟨⟨Z894,(R Z4703 u112 112),Z894,Z894⟩,⟨(R u45 Z1879 45),(R Z5517 u90 90),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2785,Z6588,Z2785,Z2785⟩,Z3764⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R Z5634 u90 90) u106 106),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨(R u60 Z2959 60),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4026 u72 72)⟩,⟨⟨Z1383,(R (R Z5243 u79 79) u90 90),Z1383,Z1383⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5749 u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3233 u64 64),(R Z7364 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4322⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4564 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1759 u106 106),Z5425,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2675 u124 124),Z6416,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3615,(R (R Z7715 u92 92) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z960,(R (R Z4774 u72 72) u79 79),Z960,Z960⟩,⟨Z1947,(R Z5541 u96 96),Z1947,Z1947⟩,⟨(R u103 Z2823 103),Z6664,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3826⟩,⟨⟨(R Z1169 u24 24),(R Z4875 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2211,(R (R Z5658 u96 96) u112 112),Z2211,Z2211⟩,⟨(R u60 Z3007 60),(R (R (R Z6975 u24 24) u70 70) u108 108),(R u60 Z3007 60),(R u60 Z3007 60)⟩,(R Z4196 u79 79)⟩,⟨⟨(R u60 Z1428 60),(R (R Z5266 u79 79) u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2510 113),Z5803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7514 u92 92),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩,(R Z4379 u96 96)⟩⟩,⟨⟨⟨Z308,Z4606,Z308,Z308⟩,⟨Z1819,(R (R Z5457 u96 96) u106 106),Z1819,Z1819⟩,⟨Z2743,(R Z6476 u24 24),Z2743,Z2743⟩,⟨Z3656,(R Z7740 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z1003,(R (R Z4800 u72 72) u90 90),Z1003,Z1003⟩,⟨(R u103 Z2016 103),(R Z5577 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2867,(R Z6798 u68 68),Z2867,Z2867⟩,Z3878⟩,⟨⟨Z1197,(R (R Z5197 u79 79) u96 96),Z1197,Z1197⟩,⟨(R u60 Z2259 60),Z5697,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3051,(R (R Z7056 u24 24) u75 75),Z3051,Z3051⟩,(R Z4231 u79 79)⟩,⟨⟨(R u93 Z1493 93),(R (R Z5297 u79 79) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),(R Z5852 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,Z7559,Z3351,Z3351⟩,(R (R Z4426 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4494 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1569 29),(R Z5350 u90 90),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),(R Z6008 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z7652 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R Z747 u16 16),(R Z4674 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1844,(R Z5501 u112 112),Z1844,Z1844⟩,⟨Z2773,(R Z6543 u108 108),Z2773,Z2773⟩,⟨Z3733,(R Z7830 u108 108),Z3733,Z3733⟩⟩,⟨⟨Z1065,(R (R Z4832 u72 72) u90 90),Z1065,Z1065⟩,⟨Z2050,(R (R Z5604 u90 90) u96 96),Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R Z6840 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z3998 u72 72) u90 90)⟩,⟨⟨(R Z1328 u10 10),(R Z5229 u79 79),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u45 Z2331 45),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7171 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4535 u96 96) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5388,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z6132,Z2628,Z2628⟩,⟨Z3540,(R (R Z7690 u92 92) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z907,(R Z4708 u112 112),Z907,Z907⟩,⟨(R u109 Z1906 109),Z5522,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2791,Z6608,Z2791,Z2791⟩,Z3774⟩,⟨⟨Z1125,(R (R Z4857 u72 72) u96 96),Z1125,Z1125⟩,⟨(R Z2159 u10 10),(R Z5639 u90 90),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2965,(R (R Z6877 u64 64) u68 68),Z2965,Z2965⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R Z1408 u92 92),(R Z5249 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2457 u16 16),(R Z5756 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3242,(R Z7489 u24 24),Z3242,Z3242⟩,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4576,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1765,(R Z5434 u90 90),Z1765,Z1765⟩,⟨(R Z2679 u124 124),Z6432,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3619,(R Z7720 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z980,(R (R (R Z4779 u72 72) u79 79) u112 112),Z980,Z980⟩,⟨Z1962,(R Z5554 u112 112),Z1962,Z1962⟩,⟨(R u103 Z2830 103),(R Z6688 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3832⟩,⟨⟨Z1177,(R (R Z4887 u72 72) u106 106),Z1177,Z1177⟩,⟨(R Z2236 u108 108),(R Z5667 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R (R (R Z6991 u64 64) u70 70) u92 92),Z3018,Z3018⟩,(R (R Z4203 u79 79) u90 90)⟩,⟨⟨(R u29 Z1470 29),(R Z5273 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2515 113),(R Z5810 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7521 u64 64) u92 92),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,Z4388⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4616,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1823,(R Z5462 u96 96),Z1823,Z1823⟩,⟨Z2748,(R (R Z6492 u24 24) u64 64),Z2748,Z2748⟩,⟨Z3672,(R Z7748 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4808 u72 72) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2024 103),Z5583,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2871,(R (R Z6806 u24 24) u68 68),Z2871,Z2871⟩,Z3882⟩,⟨⟨Z1228,(R (R Z5209 u79 79) u90 90),Z1228,Z1228⟩,⟨(R u45 Z2300 45),Z5703,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3060 60),(R (R Z7061 u75 75) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u29 Z1501 29),(R Z5302 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),Z5858,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R (R Z7577 u24 24) u64 64),Z3373,Z3373⟩,(R (R Z4443 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5366 u96 96) u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2600,(R Z6024 u68 68),Z2600,Z2600⟩,⟨Z3501,(R (R Z7667 u24 24) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5508,Z1856,Z1856⟩,⟨Z2777,Z6556,Z2777,Z2777⟩,⟨Z3741,Z7844,Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4837 u72 72) u90 90),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2059 103),(R (R Z5612 u90 90) u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2933 113),(R Z6848 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1360,(R Z5234 u79 79),Z1360,Z1360⟩,⟨(R u45 Z2337 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3181 u64 64),(R Z7324 u75 75),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4546 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1712,(R Z5401 u106 106),Z1712,Z1712⟩,⟨(R u60 Z2646 60),(R (R Z6252 u75 75) u92 92),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3566,(R (R Z7704 u64 64) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z4731,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1925,Z5531,Z1925,Z1925⟩,⟨Z2802,(R Z6628 u64 64),Z2802,Z2802⟩,Z3799⟩,⟨⟨(R Z1143 u94 94),(R (R Z4863 u72 72) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2189,(R (R Z5645 u90 90) u112 112),Z2189,Z2189⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z6947 u24 24) u70 70),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩,(R Z4042 u72 72)⟩,⟨⟨(R Z1412 u75 75),(R Z5256 u79 79),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5779 u112 112),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3255,(R Z7500 u64 64),Z3255,Z3255⟩,Z4353⟩⟩,⟨⟨⟨Z263,(R Z4594 u106 106),Z263,Z263⟩,⟨(R Z1791 u39 39),(R Z5439 u90 90),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2705,(R Z6448 u64 64),Z2705,Z2705⟩,⟨Z3635,(R Z7727 u92 92),Z3635,Z3635⟩⟩,⟨⟨Z988,(R (R Z4786 u72 72) u90 90),Z988,Z988⟩,⟨(R (R Z1975 u70 70) u110 110),(R (R Z5567 u106 106) u112 112),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2835,(R Z6708 u64 64),Z2835,Z2835⟩,Z3864⟩,⟨⟨Z1182,(R Z4892 u72 72),Z1182,Z1182⟩,⟨(R (R Z2240 u75 75) u108 108),Z5676,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3042,(R (R Z7017 u70 70) u108 108),Z3042,Z3042⟩,(R (R Z4212 u79 79) u96 96)⟩,⟨⟨(R u29 Z1474 29),(R (R Z5280 u79 79) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2519 113),(R Z5839 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z7540,Z3325,Z3325⟩,(R Z4402 u112 112)⟩⟩,⟨⟨⟨Z360,(R Z4652 u106 106),Z360,Z360⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨Z2752,(R Z6512 u92 92),Z2752,Z2752⟩,⟨Z3689,(R Z7769 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z1019,(R Z4817 u72 72),Z1019,Z1019⟩,⟨(R u103 Z2028 103),(R Z5589 u90 90),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2875,(R (R Z6817 u64 64) u68 68),Z2875,Z2875⟩,Z3950⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R Z5213 u79 79),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u45 Z2304 45),(R (R Z5710 u96 96) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3067 60),(R Z7096 u92 92),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4247 u79 79)⟩,⟨⟨(R u29 Z1507 29),(R Z5308 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),(R Z5865 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,Z7625,Z3385,Z3385⟩,(R (R Z4452 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4519 u96 96),(R Z61 u10 10),(R Z61 u10 10)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5372 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R Z6064 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3512,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4694 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5512 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2781,Z6572,Z2781,Z2781⟩,Z3760⟩,⟨⟨Z1101,(R (R Z4844 u72 72) u112 112),Z1101,Z1101⟩,⟨Z2083,(R Z5621 u90 90),Z2083,Z2083⟩,⟨(R u60 Z2950 60),(R (R Z6856 u68 68) u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1374,(R (R Z5238 u79 79) u90 90),Z1374,Z1374⟩,⟨(R u45 Z2386 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z7341 u24 24) u75 75),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩,Z4310⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4551 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1733,(R Z5410 u112 112),Z1733,Z1733⟩,⟨Z2661,(R Z6400 u64 64),Z2661,Z2661⟩,⟨Z3589,(R Z7708 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z943,(R (R Z4770 u72 72) u79 79),Z943,Z943⟩,⟨Z1940,(R Z5536 u96 96),Z1940,Z1940⟩,⟨(R u103 Z2816 103),(R Z6644 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3820⟩,⟨⟨Z1148,(R Z4870 u72 72),Z1148,Z1148⟩,⟨Z2199,(R Z5652 u90 90),Z2199,Z2199⟩,⟨(R u60 Z3002 60),(R (R Z6960 u70 70) u92 92),(R u60 Z3002 60),(R u60 Z3002 60)⟩,(R Z4047 u72 72)⟩,⟨⟨Z1418,(R (R (R Z5261 u79 79) u96 96) u106 106),Z1418,Z1418⟩,⟨(R u113 Z2506 113),(R Z5798 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3261,(R Z7506 u24 24),Z3261,Z3261⟩,(R Z4369 u90 90)⟩⟩,⟨⟨⟨(R Z273 u14 14),Z4600,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u103 Z1808 103),(R Z5449 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R Z6460 u24 24),Z2734,Z2734⟩,⟨Z3645,(R (R Z7732 u64 64) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z993,(R (R Z4792 u72 72) u106 106),Z993,Z993⟩,⟨(R u103 Z2011 103),(R Z5572 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2852,(R (R Z6766 u68 68) u75 75),Z2852,Z2852⟩,Z3874⟩,⟨⟨Z1191,(R (R Z4897 u72 72) u112 112),Z1191,Z1191⟩,⟨(R u60 Z2248 60),(R Z5692 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3047 u124 124),(R Z7029 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩,(R (R Z4226 u79 79) u106 106)⟩,⟨⟨(R u29 Z1483 29),(R (R Z5292 u79 79) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2525 49),(R (R Z5845 u106 106) u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,(R Z7545 u64 64),Z3333,Z3333⟩,Z4415⟩⟩,⟨⟨⟨(R (R Z379 u16 16) u24 24),(R Z4657 u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1832,(R Z5490 u106 106),Z1832,Z1832⟩,⟨Z2762,(R (R Z6529 u64 64) u92 92),Z2762,Z2762⟩,⟨Z3708,(R Z7797 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4822 u72 72),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2042,(R Z5594 u90 90),Z2042,Z2042⟩,⟨Z2879,(R (R Z6823 u24 24) u68 68),Z2879,Z2879⟩,(R (R Z3983 u72 72) u79 79)⟩,⟨⟨Z1254,(R Z5218 u79 79),Z1254,Z1254⟩,⟨(R u109 Z2318 109),(R Z5716 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7110 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4252 u79 79)⟩,⟨⟨(R u29 Z1555 29),(R Z5316 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z5960 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3430,(R (R (R Z7636 u24 24) u92 92) u108 108),Z3430,Z3430⟩,(R Z4466 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24767 ok24767)
