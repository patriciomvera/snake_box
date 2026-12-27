import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443416757) (lf 57349) (lf 57349)) (node (lf 48932092846103) (lf 783715955963707422) (lf 48932092846103) (lf 48932092846103)) (node (lf 103916265447589) (lf 8264898036627138740254) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 127552476479496) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 11208417415) (lf 3178765) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 864791188510081078) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288604825) (lf 117659019165736) (lf 106115288604825) (lf 106115288604825)) (node (lf 104576584825608356753915930) (lf 6051207677487115059220) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 25840603766799) (lf 3440955) (lf 25840603766799) (lf 25840603766799)) (node (lf 128104984289417) (lf 8264952072126085890064) (lf 128104984289417) (lf 128104984289417)) (node (lf 11806492703664705601592) (lf 123157382692916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 15839133804) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221903) (lf 8855446045267516456984) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 828744803063103510) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 7305739405685070168100) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1335431) (lf 17248985325) (lf 1335431) (lf 1335431)) (node (lf 119309428007049) (lf 10940039198) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638441930791) (lf 7822230222052832739358) (lf 34638441930791) (lf 34638441930791)) (node (lf 103366625961301253300994070) (lf 6051207673089068548108) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 84122371432583) (lf 3162391) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 1564861) (lf 8855301941074556616748) (lf 1564861) (lf 1564861)) (node (lf 12987084341976450695256) (lf 90170020102166) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745222795) (lf 3342661) (lf 11745222795) (lf 11745222795)) (node (lf 8633859947400709554314) (lf 117657408552976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 118760409858116) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 8264898035527627112476) (lf 132503030849705) (lf 132503030849705)) (node (lf 972888033719779464) (lf 13288562758) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958119) (lf 9002902910864219226148) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2483200005) (lf 17181819070) (lf 2483200005) (lf 2483200005)) (node (lf 10478020865789331144716) (lf 864785690750451747) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135802102669463) (lf 8265096195010743402526) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 7231862344203410636812) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793297612932) (lf 3473695) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 6641512492847125954576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094074909) (lf 98967723868206) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 8560027923010472411158) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316511015053) (lf 3408215) (lf 97316511015053) (lf 97316511015053)) (node (lf 130303739125901) (lf 86871619387416) (lf 130303739125901) (lf 130303739125901)) (node (lf 15369674949) (lf 8265105231896812109908) (lf 15369674949) (lf 15369674949)) (node (lf 132506789159081) (lf 129756868477016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447049751) (lf 734172511369134104) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497287824) (lf 6715425576528734748700) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 62128917192777) (lf 747687708499165220) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1153040263674855512) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 1543577607) (lf 1543577607)) (node (lf 104464276209814) (lf 1008901984982138926) (lf 104464276209814) (lf 104464276209814)) (node (lf 35737953558569) (lf 7379517376979811090472) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509721) (lf 101164599672846) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9887652990688889487364) (lf 3391789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92919941079177) (lf 86871082516496) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228309039) (lf 117659421818926) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 134151425392676) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 61026049810471) (lf 8264952076524132401176) (lf 61026049810471) (lf 61026049810471)) (node (lf 1646665) (lf 882790748243132424) (lf 1646665) (lf 1646665)) (node (lf 1639371844329750628) (lf 792724804888477732) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 100615985488007) (lf 810737553593761820) (lf 100615985488007) (lf 100615985488007)) (node (lf 64324987412517) (lf 7822320292945868685340) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 972886381565771846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662547)))) (node (node (node (node (lf 286727) (lf 1684411689229664342) (lf 286727) (lf 286727)) (node (lf 48932092846089) (lf 864780749256523806) (lf 48932092846089) (lf 48932092846089)) (node (lf 134702591025301) (lf 7822194193255813709854) (lf 134702591025301) (lf 134702591025301)) (node (lf 972894631594852500) (lf 828759097586679816) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 1080963977066709046) (lf 99517413531813) (lf 99517413531813)) (node (lf 864792845495894168) (lf 7895990184446622285868) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321693) (lf 9932767252) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961448974183116652550) (lf 3375425) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8560081976655523119240) (lf 8855256889685120040976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 8265006136212335362102) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274567) (lf 17181311104) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010555477762724118670) (lf 6641539521041959993372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57730333745161) (lf 11006861348) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648379043718709350) (lf 9002839860469435924516) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 1597579) (lf 17181868268) (lf 1597579) (lf 1597579)) (node (lf 7969822186296669536392) (lf 878297596123529256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 30239992635415) (lf 8264961087021922041886) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 101164465455116) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 84122371432581) (lf 3326231) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 1080980466318344259) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564851) (lf 7896161321232462676012) (lf 1564851) (lf 1564851)) (node (lf 1843416) (lf 107762206408726) (lf 1843416) (lf 1843416))) (node (node (lf 11745353871) (lf 3260743) (lf 11745353871) (lf 11745353871)) (node (lf 33538124849165) (lf 6346382606463792283672) (lf 33538124849165) (lf 33538124849165)) (node (lf 1614019) (lf 8265105220901695832128) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 13288210502) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 734173610343907344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 6715389547731715719196) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906414733) (lf 15570526312) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 9076770951952484466724) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10000343173) (lf 2105585) (lf 10000343173) (lf 10000343173)) (node (lf 86321998758028) (lf 954857684640227372) (lf 86321998758028) (lf 86321998758028)) (node (lf 135802505322663) (lf 8855401012569777553438) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 8707601870102859120652) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1006739467) (lf 3195173) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174565) (lf 7895891089861657165840) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559197) (lf 7822284274044454305838) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 9076536757075279380502) (lf 1876131) (lf 1876131))) (node (node (lf 792713258540826760) (lf 3277145) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915728511117) (lf 8264898033328603856920) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 140751984918616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 810737553325326360) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 8855247889082935050268) (lf 3557187603) (lf 3557187603)) (node (lf 1513271053890756680) (lf 1044925283906158628) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141303419363505))) (node (node (node (lf 2617368583) (lf 3326211) (lf 2617368583) (lf 2617368583)) (node (lf 303139) (lf 11677491246) (lf 303139) (lf 303139)) (node (lf 35737953542169) (lf 7822284270745919422504) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622395033) (lf 140747018862606) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 10537246859) (lf 3408175) (lf 10537246859) (lf 10537246859)) (node (lf 128104984289447) (lf 6641602564839673528336) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575599) (lf 8264961099116549947444) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 101166210285606) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004465171) (lf 3342691) (lf 29139004465171) (lf 29139004465171)) (node (lf 11142328850567594852390) (lf 8264961083723387158552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 40136939708425) (lf 1107970729612066824) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329701420) (lf 7969741127546529169444) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 6715326495144419672198) (lf 864780749122306076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299813) (lf 7896161312436369653788) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972254741) (lf 1153040260453589080) (lf 48933972254741) (lf 48933972254741)) (lf 16309182643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577880247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094462613) (lf 900806791725080606) (lf 101715094462613) (lf 101715094462613)) (node (lf 6936804533563976614036) (lf 94568603549726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367))) (node (node (lf 40133852274697) (lf 3457297) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229469349) (lf 954868685058244672) (lf 125906229469349) (lf 125906229469349)) (node (lf 499755) (lf 7379508371979579588652) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 6125057704176870785044) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731956875) (lf 3506497) (lf 9731956875) (lf 9731956875)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 116560447045686) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 118759604551736) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525703317) (lf 3309941) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906183) (lf 1441947) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194343) (lf 8560172045895129923620) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1089541) (lf 16376496316) (lf 1089541) (lf 1089541)) (node (lf 237595) (lf 900812289283219496) (lf 237595) (lf 237595)) (node (lf 93696104730989123407855654) (lf 8265006123018195828766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 118756651761676) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110512261111941) (lf 3391773) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059377319) (lf 15033720928) (lf 100617059377319) (lf 100617059377319)) (node (lf 1466523) (lf 8265105209906579554348) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 134150485868566) (lf 876645) (lf 876645))) (node (node (lf 44531361898509) (lf 3211601) (lf 44531361898509) (lf 44531361898509)) (node (lf 11068532865973856059428) (lf 8264843990133075312664) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 11953940565910847266882) (lf 123158187999296) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807456308923179341512744) (lf 140750776959046) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 30238247673875) (lf 864770297789153296) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833297) (lf 8855211860285916020764) (lf 132503030833297) (lf 132503030833297)) (node (lf 1933452) (lf 15972917358) (lf 1933452) (lf 1933452)) (node (lf 70926084202601) (lf 882806693846089784) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 11074117765) (lf 17248952513) (lf 11074117765) (lf 11074117765)) (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 131951999451166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 972874285931233292) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 11476770955) (lf 3326245) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999399) (lf 6715317483540607893520) (lf 57728185999399) (lf 57728185999399)) (node (lf 1548469) (lf 7896107279136445759534) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515))) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 6936768500368374268044) (lf 7822194189957278826520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430052551) (lf 1269883) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985504407) (lf 1008895936929988632) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 7822239228152575868956) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 135251742384246) (lf 1728595) (lf 1728595)) (lf 141303419314353))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 1351843) (lf 963869282075574307) (lf 1351843) (lf 1351843)) (node (lf 101717107974313) (lf 7896107275837910876200) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 7231862345302922264590) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 10537279629) (lf 3424565) (lf 10537279629) (lf 10537279629)) (node (lf 101716705222821) (lf 7822194185559232315408) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819292319) (lf 105565196386356) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 135251071254566) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3260777) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524510375) (lf 105563317338136) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745223) (lf 882790748511567884) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 972874287541846052) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551489900678) (lf 1008892084880957468) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93091568025198314593337364) (lf 8265105201110486532124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 81372987424776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1675403390463148084)))) (node (node (node (node (lf 1335429) (lf 135805189939383) (lf 1335429) (lf 1335429)) (node (lf 119309428007063) (lf 1008893184392585246) (lf 119309428007063) (lf 119309428007063)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 78074720927756) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 79791760605864921497911300) (lf 3195157) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855906) (lf 1008911876090257472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516123) (lf 8264961094718503436332) (lf 516123) (lf 516123)) (node (lf 70925010313305) (lf 7305649324896429572116) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 10671497359) (lf 3195205) (lf 10671497359) (lf 10671497359)) (node (lf 11611234443) (lf 109960827043856) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 135252279214136) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3309943) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524526737) (lf 7084306414808068325404) (lf 97318524526737) (lf 97318524526737)) (node (lf 119310502109321) (lf 13153894427) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194287) (lf 9445615761434799013924) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 16577847487) (lf 4630585349) (lf 4630585349)) (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 105015777091751) (lf 7896107270340352737310) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 135249326424076) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 110512261243017) (lf 3522845) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360903) (lf 16107044931) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 6789140491931134230550) (lf 876647) (lf 876647))) (node (node (lf 1225023080250851340) (lf 3391829) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318390292645) (lf 6641539518842936737816) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953940565910645915652) (lf 8855401035659521736776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404873) (lf 16375513168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47832447000599) (lf 1080953530431176720) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 7822203199355556839452) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1622158) (lf 16509788278) (lf 1622158) (lf 1622158)) (node (lf 70926084186193) (lf 1071957878195994680) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 13221798021) (lf 13221798021)) (node (lf 10551960982613777399822) (lf 864786790463569966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 792716007318929422) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 24740957888523) (lf 3260711) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727112224777) (lf 6346391609265000529936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564735) (lf 8855392014166615818286) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 118758262374436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 8264925054926368129048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 9127813128) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 140753461313646) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 972885282054144068) (lf 14295916691) (lf 14295916691)) (lf 7986913395))) (node (node (node (lf 13355786375) (lf 3227913) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 101717107875993) (lf 8855392010868080934952) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 828759097989333006) (lf 1007709) (lf 1007709))) (node (node (lf 11611119757) (lf 3178809) (lf 11611119757) (lf 11611119757)) (node (lf 128105521160357) (lf 8264925050528321617936) (lf 128105521160357) (lf 128105521160357)) (node (lf 1564831) (lf 8265096207105371308084) (lf 1564831) (lf 1564831)) (node (lf 16443613413) (lf 13288996934) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 8855392002071987912728) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 1044920335231418382) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974509) (lf 1098975077108449316) (lf 1974509) (lf 1974509))) (node (node (lf 31337759301653) (lf 10940022812) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025331) (lf 123155772080156) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 11812274184) (lf 134704470319301) (lf 134704470319301)) (lf 16443662549))))) (node (node (node (node (node (lf 90117) (lf 134705544077493) (lf 90117) (lf 90117)) (node (lf 31337759285257) (lf 810737553727979550) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 92369580261406) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 130851011411976) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 13355901063) (lf 3195149) (lf 13355901063) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 954863182198366262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864792845495992488) (lf 123156577386536) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 90169885884436) (lf 1728667) (lf 1728667))) (node (node (lf 25840603750411) (lf 3473723) (lf 25840603750411) (lf 25840603750411)) (node (lf 128105521160329) (lf 8855247882485865283600) (lf 128105521160329) (lf 128105521160329)) (node (lf 1441222253865320508) (lf 131953475846196) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15369543845) (lf 15973351534) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 96218744414351) (lf 123155503644696) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333810761) (lf 1044920335768289302) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 7969822192339821985828) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597575) (lf 17248985277) (lf 1597575) (lf 1597575)) (node (lf 828746454143238280) (lf 10603749406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772698647) (lf 7896017198347805163550) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 90169349013516) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 92919001325703) (lf 3211543) (lf 92919001325703) (lf 92919001325703)) (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548467) (lf 105564659515436) (lf 1548467) (lf 1548467)) (node (lf 12987084341976450695248) (lf 91269531746326) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 96217938911367) (lf 3162439) (lf 96217938911367) (lf 96217938911367)) (node (lf 1417261) (lf 123154966773776) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 130855037943876) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783057) (lf 8855193845887406506012) (lf 106114751783057) (lf 106114751783057)) (node (lf 1044945627757707400) (lf 1269840) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 9445624768634053771300) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630683653) (lf 16510730430) (lf 4630683653) (lf 4630683653)) (node (lf 10478164998020038606868) (lf 864785697394393132) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135801968418983) (lf 8855392005370522796062) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 7305649320498383061004) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7379454317793767399558) (lf 3490079) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322021408760414342) (lf 6715299469142098378768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 8707601875600417259542) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015049) (lf 3424599) (lf 97316511015049) (lf 97316511015049)) (node (lf 103915728511141) (lf 6715371531134182948888) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295801989) (lf 117661971955796) (lf 14295801989) (lf 14295801989)) (node (lf 1080992019110461640) (lf 130856380121176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84022336846697872777953286) (lf 734173610880778264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827363070096) (lf 7379508363183486566428) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53331750363153) (lf 828752501791981604) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 1044942872669454404) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 2617319431) (lf 2617319431)) (node (lf 104464276209806) (lf 1008913530592428078) (lf 104464276209806) (lf 104464276209806)) (node (lf 35737953558553) (lf 7896026211044618059816) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 9530114062) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 86321394720907) (lf 3457325) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447402149) (lf 6715371526736136437776) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309023) (lf 8855446057362144362542) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 135250937036836) (lf 7047258149) (lf 7047258149))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61027123585063) (lf 98966247473176) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120453701) (lf 972862740790706184) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429734148749317144620) (lf 6789149506826970382372) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118208171532423) (lf 810733699330375708) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638464533) (lf 7896107269240841109532) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1044943975603830854) (lf 1744981) (lf 1744981)) (lf 16443662515)))) (node (node (node (node (lf 548871) (lf 1684411689229664310) (lf 548871) (lf 548871)) (node (lf 10330573011789929414664) (lf 864777994370547742) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 7895981169550786134046) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109332) (lf 972874285662797832) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 22541129293831) (lf 3211535) (lf 22541129293831) (lf 22541129293831)) (node (lf 95119098552453) (lf 12215148598) (lf 95119098552453) (lf 95119098552453)) (node (lf 864792845361676440) (lf 8264925065921484406828) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820701) (lf 118757188632596) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961448981879765196806) (lf 3408193) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8560118005452542083208) (lf 100065222246416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744825) (lf 105565330604086) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 107764488110136) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 3539315) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 7084261378811794538524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125765) (lf 11141341222) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503521126143666995246) (lf 9076626836764408348708) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1335443) (lf 140753864851644) (lf 1335443) (lf 1335443)) (node (lf 972878684850667656) (lf 810740302842593320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 65424633258023) (lf 100066161770526) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 107761535320076) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110510650499205) (lf 3424537) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811084653856798556166) (lf 14227767363) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564843) (lf 8265096202707324796972) (lf 1564843) (lf 1564843)) (node (lf 2097377) (lf 108861718052886) (lf 2097377) (lf 2097377))) (node (node (lf 6420178585566483398790) (lf 3293511) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59927477723173) (lf 6420169582758764707864) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630403) (lf 8855401031261475225664) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 118760544075846) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309060) (lf 711647910458277904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318390276241) (lf 7379472334386467536924) (lf 97318390276241) (lf 97318390276241)) (node (lf 1933508) (lf 15838961772) (lf 1933508) (lf 1933508)) (node (lf 62129856946281) (lf 9076843009546522525732) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074084997) (lf 2105569) (lf 11074084997) (lf 11074084997)) (node (lf 103364630364308) (lf 1008900885470511148) (lf 103364630364308) (lf 103364630364308)) (node (lf 135801968320663) (lf 117658348077086) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 8781388846397831544844) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 2885787659) (lf 3227941) (lf 2885787659) (lf 2885787659)) (node (lf 22542605918217) (lf 83572547584016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581245) (lf 7896071250339426730030) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 9445471638550141501462) (lf 1925351) (lf 1925351))) (node (node (lf 96766755192972) (lf 3342681) (lf 96766755192972) (lf 96766755192972)) (node (lf 130304007577741) (lf 8855193843688383250456) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027664485213765386246) (lf 123159664394326) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110232232) (lf 130857453863016) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615582834835) (lf 819744752580083736) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791027728) (lf 828753601303609382) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 141303419347177))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 35737953443865) (lf 8265006128515753967656) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008925627905638600) (lf 6125057700878335901710) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11610988683) (lf 3457327) (lf 11610988683) (lf 11610988683)) (node (lf 101716168335497) (lf 6715389541134645952528) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575583) (lf 100067638165556) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 11140726822) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3178857) (lf 46731190509587) (lf 46731190509587)) (node (lf 11142328842320922066958) (lf 100065759117336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933703852103) (lf 10403020812) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177963) (lf 828759099465728036) (lf 16175177963) (lf 16175177963))) (node (node (lf 7895918115861830975622) (lf 864776894858919964) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 64324987297813) (lf 8265096193911231774748) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1108013062084804712) (lf 64327403610133) (lf 64327403610133)) (lf 1108019665060905138)))) (node (node (node (node (lf 1106053) (lf 16577781975) (lf 1106053) (lf 1106053)) (node (lf 119307280507029) (lf 954849988058832926) (lf 119307280507029) (lf 119307280507029)) (node (lf 9002857885867424759972) (lf 7084333437505344225310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 972852292208951304) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 40134926016521) (lf 3522833) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 499739) (lf 8855247897879028072492) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 792723704303091732) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387271) (lf 3522881) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154485291) (lf 105562780467216) (lf 3154485291) (lf 3154485291)) (node (lf 141300197695665) (lf 8265105215404137693238) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798631) (lf 127555697705016) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 3211639) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125705) (lf 1441915) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194343) (lf 8707745998485074772004) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 872488965) (lf 17249001711) (lf 872488965) (lf 872488965)) (node (lf 253979) (lf 11274616867) (lf 253979) (lf 253979)) (node (lf 93696104730989123407855638) (lf 8855301933377975222302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 127552744914956) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92919001391241) (lf 3440925) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (node (lf 1400987) (lf 8855401020266358947884) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 135249997512726) (lf 942181) (lf 942181))) (node (node (lf 44531361898505) (lf 3244369) (lf 44531361898505) (lf 44531361898505)) (node (lf 11068532857727317475340) (lf 85772107743256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 11953868501719538221060) (lf 131954281152576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282128667113555558440) (lf 14496235600) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830433718291) (lf 954842291477438480) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751733905) (lf 94568469331996) (lf 106114751733905) (lf 106114751733905)) (node (lf 15839297676) (lf 16375832692) (lf 15839297676) (lf 15839297676)) (node (lf 62129856913489) (lf 101166881570872) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13221601413) (lf 17248952545) (lf 13221601413) (lf 13221601413)) (node (lf 10551816850382935736334) (lf 11543273516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076626847213796245654) (lf 8264916056523206393896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 6051198666989325418510) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 11476787339) (lf 3162407) (lf 11476787339) (lf 11476787339)) (node (lf 57727112241161) (lf 7822122127965194256400) (lf 57727112241161) (lf 57727112241161)) (node (lf 12684992669) (lf 8265042160611307880494) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 107763145932836) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3539291) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 8264916047727113371672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 698139315229851656) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 135255768875116) (lf 7315742763) (lf 7315742763))) (node (node (lf 118208171548823) (lf 10939990040) (lf 118208171548823) (lf 118208171548823)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1044936279022436408) (lf 5839167571) (lf 5839167571)) (lf 1085498367919587504))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 101717107974297) (lf 8855337967672552390696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627771322520) (lf 7305649321597894688782) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11611021453) (lf 3359031) (lf 11611021453) (lf 11611021453)) (node (lf 97318121808009) (lf 8855211853688846254096) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564855) (lf 7822320306140008218676) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 140748629475366) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465157) (lf 3309929) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318524510351) (lf 7822320290746845429784) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166964745) (lf 1044920335097200652) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 1044931881579905060) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551422750854) (lf 1008913529384468508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93091568025198314593222676) (lf 8855401011470265925660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 82472499068936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724904574675183108148)))) (node (node (node (node (lf 1597573) (lf 1112522164304265398) (lf 1597573) (lf 1597573)) (node (lf 101715094446217) (lf 1008913529518686238) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424645268) (lf 8855220868584682405918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 81373255860236) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 79791760605869319544422404) (lf 3227925) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1007679) (lf 100067101294636) (lf 1007679) (lf 1007679)) (node (lf 70925010313297) (lf 7969732111551181389844) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 11745239183) (lf 3227973) (lf 11745239183) (lf 11745239183)) (node (lf 15772000427) (lf 8855391997673941401616) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 7896107289032050409536) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 140749837434936) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 3342711) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 7379454319987958022172) (lf 132503030849709) (lf 132503030849709)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958123) (lf 7969885242734605287460) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1409392645) (lf 17181884654) (lf 1409392645) (lf 1409392645)) (node (lf 1269907) (lf 810742494416699427) (lf 1269907) (lf 1269907)) (node (lf 105015777091735) (lf 8855337962174994251806) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068054) (lf 140746884644876) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 6198790635083801870468) (lf 3359007) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 5756068777307456864272) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 7231862349700968775702) (lf 942183) (lf 942183))) (node (node (lf 1225023080250851336) (lf 3424597) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97318390292621) (lf 7084261376612771282968) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295834821) (lf 117661166649416) (lf 14295834821) (lf 14295834821)) (node (lf 132506789404841) (lf 16509747280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 30238650327059) (lf 9663963152) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855301943827497320616) (lf 8264925057125391384604) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15973531790) (lf 17180917787) (lf 15973531790) (lf 15973531790)) (node (lf 70926084153425) (lf 107763951337540) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105014031999119) (lf 900815593925050414) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558581) (lf 8264952085320225423400) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 6789077437138304417806) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 24740957921293) (lf 3309863) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 6641539514444890226704) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592311) (lf 116559910174766) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 127554355527716) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3440993) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 95667712540696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 738675560167014408) (lf 14430036103) (lf 14430036103)) (node (lf 130857723322538) (lf 135256305746036) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 100615985488019) (lf 756694358065217564) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579237) (lf 8265006121918684200988) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 972885279906660420) (lf 16309215443) (lf 16309215443)) (lf 7852679219))) (node (node (node (lf 10134610055) (lf 3260681) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288703145) (lf 116559507521576) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 972874286065451022) (lf 778323) (lf 778323))) (node (node (lf 6346382602072256233604) (lf 3211577) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104447385737) (lf 95667175669776) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1441872) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371656237074) (lf 3309933) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221927) (lf 116558433779736) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 10403086356) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 1107982276363206692) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346069) (lf 10469531676) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517816152213) (lf 131951865233436) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 101164197019656) (lf 117112149942421) (lf 117112149942421)) (lf 16443662517))))) (node (node (node (node (node (lf 155653) (lf 1103514964915290292) (lf 155653) (lf 155653)) (node (lf 48929945329673) (lf 819744752982736926) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973625493) (lf 6420241643651337650206) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 135249057988616) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 13356032135) (lf 3244301) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864792845495992472) (lf 131952670539816) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1720474) (lf 11812372500) (lf 1720474) (lf 1720474))) (node (node (lf 25840603750407) (lf 3506491) (lf 25840603750407) (lf 25840603750407)) (node (lf 6789194545579406164104) (lf 98965710602256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1441222253865320504) (lf 7379562420672666271798) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449944167) (lf 16376004724) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403384971407) (lf 131951596797976) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933703852041) (lf 11006148635) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941677) (lf 8560118002699601379364) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1204363) (lf 17248919741) (lf 1204363) (lf 1204363)) (node (lf 972861642219094152) (lf 774711505823563816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 91268860657676) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110511187370119) (lf 3277079) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628540203047) (lf 13422362691) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548459) (lf 7896107278036934131756) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450662480) (lf 11812388886) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 10671480967) (lf 3211591) (lf 10671480967) (lf 10671480967)) (node (lf 24741897609229) (lf 131951059927056) (lf 24741897609229) (lf 24741897609229)) (node (lf 614467) (lf 8855392024062220468288) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 135253084520516) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 92369446043676) (lf 132504104607919) (lf 132504104607919)) (node (lf 1044953874296258696) (lf 14496784472) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911023) (lf 8560262117887677497380) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630814725) (lf 2105473) (lf 4630814725) (lf 4630814725)) (node (lf 10478164998020038606860) (lf 900814488306475052) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 135801968418967) (lf 116558836432926) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 7969732107153134878732) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7379454317793767399556) (lf 3522847) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486322024707295297670) (lf 7379382255796850196496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 8781388851895389683734) (lf 1925349) (lf 1925349))) (node (node (lf 97316510998665) (lf 3539287) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318390243469) (lf 7379454317788934766616) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369543813) (lf 8855446078252865290324) (lf 15369543813) (lf 15369543813)) (node (lf 1080992019110461608) (lf 134154915053656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84023517546404981246148614) (lf 756688304778575896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 7822230220953321111580) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 882795697320525860) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 8560262135479863541828) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 4764803079) (lf 4764803079)) (node (lf 855771350710796430) (lf 1080959579020197934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772715033) (lf 8264961092519480180776) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622493337) (lf 130851414065166) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 95117487743115) (lf 3506477) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716705222823) (lf 7379454313390888255504) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228243487) (lf 123156980039726) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 140748495257636) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220629) (lf 3162467) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 7379517368183718068248) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964805) (lf 1044920334828765192) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639371844329750572) (lf 7231871364596804927524) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 118209782210711) (lf 819744752848519196) (lf 118209782210711) (lf 118209782210711)) (node (lf 64325255864357) (lf 8855337961075482624028) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369429) (lf 127553751547984) (lf 48933972369429) (lf 48933972369429)) (lf 16577880275)))) (node (node (node (node (lf 155659) (lf 13798700558169410289718) (lf 155659) (lf 155659)) (node (lf 10330573028832560988180) (lf 900806791724818462) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702859460757) (lf 8264916051025648255006) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 882780299124572168) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 40133315338247) (lf 3244303) (lf 40133315338247) (lf 40133315338247)) (node (lf 125905692598437) (lf 12214362166) (lf 125905692598437) (lf 125905692598437)) (node (lf 516157) (lf 95669054717996) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 135249863294996) (lf 6510338135) (lf 6510338135))) (node (node (lf 87420906365067) (lf 3440961) (lf 87420906365067) (lf 87420906365067)) (node (lf 8560118009301034123400) (lf 7822284257551779889168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744817) (lf 109963377180726) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 108863999754296) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657349) (lf 3195253) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781442908838841073806) (lf 7379409283991684235292) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 11141079078) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 7305793448880598712356) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1597587) (lf 17181868220) (lf 1597587) (lf 1597587)) (node (lf 972878684850651272) (lf 864783498371137576) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 65424633159703) (lf 7822284265248361283614) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 108861046964236) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 92919001325701) (lf 3522841) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811120682653817520134) (lf 1008923970718318627) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564827) (lf 8855392013067104190508) (lf 1564827) (lf 1564827)) (node (lf 17181712600) (lf 10066984982) (lf 17181712600) (lf 17181712600))) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (node (lf 59926403915789) (lf 7084252369413516525592) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 130855172161606) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237015) (lf 819744752043212816) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 7822194192156302082076) (lf 132503030833321) (lf 132503030833321)) (node (lf 1605772) (lf 15972810779) (lf 1605772) (lf 1605772)) (node (lf 70926084202605) (lf 828759099599945766) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 13221568645) (lf 2105537) (lf 13221568645) (lf 13221568645)) (node (lf 103364630364300) (lf 1080958479508570156) (lf 103364630364300) (lf 103364630364300)) (node (lf 7010591510958326464662) (lf 8855446048566051340318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 9076536751577721241612) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 5033287691) (lf 3260709) (lf 5033287691) (lf 5033287691)) (node (lf 57727112241189) (lf 6346382602065745772560) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887))) (node (node (lf 96766755192968) (lf 3359067) (lf 96766755192968) (lf 96766755192968)) (node (lf 103915460010125) (lf 92369177608216) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736542807803314182) (lf 131955757547606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992018976014504) (lf 135255500439656) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118207768879251) (lf 864780748853870616) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 7084369465202851627036) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884049936) (lf 1044926383417786406) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 132507057856689))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 352291) (lf 864790095440904244) (lf 352291) (lf 352291)) (node (lf 11511025036863824265240) (lf 8855301938875533361192) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905638552) (lf 792723703900438542) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 95117487743109) (lf 3506479) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160359) (lf 7084324422609508073488) (lf 128105521160359) (lf 128105521160359)) (node (lf 1581247) (lf 7822284277342989189172) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 127554489745446) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567594852366) (lf 7822284261949826400280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874311) (lf 738675560435449868) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873069) (lf 882802294994272292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026205551489900690) (lf 954852741669879836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93089501971846011145191444) (lf 8855392004271011168284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 76974940848136) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)))) (node (node (node (node (lf 1138821) (lf 16577781943) (lf 1138821) (lf 1138821)) (node (lf 101715094462601) (lf 963859941058854942) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1044909887320621064) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 79790579942186610048679940) (lf 3490067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 963875879145439267) (lf 125906229502117) (lf 125906229502117)) (node (lf 1007677) (lf 98967589650476) (lf 1007677) (lf 1007677)) (node (lf 53332690018385) (lf 6789140490831622602772) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731956871) (lf 3547567) (lf 9731956871) (lf 9731956871)) (node (lf 3020251147) (lf 7822320286348798918672) (lf 3020251147) (lf 3020251147)) (node (lf 869299194305118384) (lf 8855401025763917086774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 129754720993336) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318524526761) (lf 8855148809891132719132) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595147913) (lf 12349300792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974511) (lf 8781532974780047196196) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1409359877) (lf 17249001663) (lf 1409359877) (lf 1409359877)) (node (lf 221203) (lf 11275624488) (lf 221203) (lf 221203)) (node (lf 101717107957927) (lf 105563719991326) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 130851279847436) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187435657) (lf 3473693) (lf 110511187435657) (lf 110511187435657)) (node (lf 100616656707719) (lf 15033983072) (lf 100616656707719) (lf 100616656707719)) (node (lf 855787295240175770) (lf 117659287601196) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 827459) (lf 6125057705276382412822) (lf 827459) (lf 827459))) (node (node (lf 44531361882121) (lf 3293521) (lf 44531361882121) (lf 44531361882121)) (node (lf 11068532865973856059404) (lf 6346391613663047041048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 11953940559313576148996) (lf 116561655005256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960348811304) (lf 15570108496) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 30238650343447) (lf 1008895936393117712) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030800529) (lf 7084333436405832597532) (lf 132503030800529) (lf 132503030800529)) (node (lf 16040648847) (lf 16509747227) (lf 16040648847) (lf 16040648847)) (node (lf 70926084202577) (lf 1044936280431722552) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 11074183301) (lf 17248952513) (lf 11074183301) (lf 11074183301)) (node (lf 10551960965571011592206) (lf 819750800632234030) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076653869361651826838) (lf 8855211866882985787432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 82472901722126) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 765696608578928779) (lf 3211559) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 31338833158153) (lf 8264843985735028801552) (lf 31338833158153) (lf 31338833158153)) (node (lf 1548461) (lf 109962840309806) (lf 1548461) (lf 1548461)) (node (lf 1990851) (lf 108862657576996) (lf 1990851) (lf 1990851))) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 8707655931444491223180) (lf 94568200896536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127008023060679) (lf 698140414741495816) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 134156391448686) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 10201096216) (lf 100615582834823) (lf 100615582834823)) (node (lf 16308920467) (lf 100066027552796) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 891820488761327684) (lf 14430150867) (lf 14430150867)) (lf 1153054011731837104))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 1080962877555081268) (lf 1400995) (lf 1400995)) (node (lf 106115288719529) (lf 109962437656616) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 7969732108252646506510) (lf 778333) (lf 778333))) (node (node (lf 10537246853) (lf 3408183) (lf 10537246853) (lf 10537246853)) (node (lf 128104984289445) (lf 94567664025616) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819226783) (lf 7896107282434980642868) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 12349472824) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509573) (lf 3342697) (lf 46731190509573) (lf 46731190509573)) (node (lf 131403519221931) (lf 109961363914776) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 10403037198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 1062946280089419812) (lf 16175177957) (lf 16175177957))) (node (node (lf 1253401) (lf 1080949679992365084) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 117658213859356) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 90169080578056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13724904574675183108148)))) (node (node (node (node (lf 1138823) (lf 1007731) (lf 1138823) (lf 1138823)) (node (lf 119307280490633) (lf 1080953531370700830) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 6051198665889813790732) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605869320014209030) (lf 3277077) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412526037914533249156) (lf 1080969474624847936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 417835) (lf 7896071249239915102252) (lf 417835) (lf 417835)) (node (lf 70925010280529) (lf 8560027921910960783380) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 96217938911371) (lf 3260741) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231119024) (lf 8265042170506912530496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 108864805060676) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 7822176177757792567324) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107668906121) (lf 13154345028) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943791) (lf 8560181053094384680996) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483134469) (lf 140753999085758) (lf 2483134469) (lf 2483134469)) (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 109961766567966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270018969750) (lf 6125057699778824273932) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 7379382255801213173892) (lf 3408159) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 5829855753602429288464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575901) (lf 8264952088618760306734) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 7305649325995941199894) (lf 843843) (lf 843843))) (node (node (lf 1225023080250834952) (lf 3539285) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 130304007577771) (lf 7822131139562495524888) (lf 130304007577771) (lf 130304007577771)) (node (lf 15369576645) (lf 123158724870216) (lf 15369576645) (lf 15369576645)) (node (lf 128108608430249) (lf 17180917840) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47830836371475) (lf 10939924496) (lf 47830836371475) (lf 47830836371475)) (node (lf 8855234388183685070992) (lf 8855220867485170778140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1949838) (lf 17181139072) (lf 1949838) (lf 1949838)) (node (lf 13577380161132323242088) (lf 118759067680848) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 954858784151855150) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772813353) (lf 8855247895680004816936) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764505) (lf 90169483231246) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 24740957888517) (lf 3326247) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318121824421) (lf 6715326490739862650896) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 129753378816036) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3473761) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 747682759421771784) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 140753863966836) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 774708756574732316) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579221) (lf 8855301932278463594524) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 1044942876092203076) (lf 14430134419) (lf 14430134419)) (lf 111830139851395719213236274))) (node (node (node (lf 11208351879) (lf 3293449) (lf 11208351879) (lf 11208351879)) (node (lf 29140078338053) (lf 864791188308672547) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288703129) (lf 8265105207707556298792) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 1107982274886811662) (lf 1007711) (lf 1007711))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 101716705222793) (lf 7379508356586416799760) (lf 101716705222793) (lf 101716705222793)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 14496956504) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3162479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015240155279) (lf 8265105198911463276568) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745221) (lf 10403102742) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177901) (lf 1153018272636993572) (lf 16175177901) (lf 16175177901))) (node (node (lf 31337759301641) (lf 756694358199435294) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319253) (lf 9127460872) (lf 134704470319253) (lf 134704470319253)) (lf 16443547861))))) (node (node (node (node (node (lf 548869) (lf 2023543) (lf 548869) (lf 548869)) (node (lf 48932092846101) (lf 819741998096760862) (lf 48932092846101) (lf 48932092846101)) (node (lf 134702591025317) (lf 7084324430306089467934) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 140746616209416) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 7305658333200028598407) (lf 3293453) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 1008913531129298998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 833265998702641304) (lf 7084333445201925619756) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321749) (lf 101165002326036) (lf 6510321749) (lf 6510321749))) (node (node (lf 9961376916589078724614) (lf 3350935) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8560118009301034123428) (lf 7822239221555506102288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1441222253865304120) (lf 7896071254737473241142) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7986815079) (lf 16510222454) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403384938639) (lf 6198817663272125448220) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 11007123492) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 8781478931584518651940) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 16443613373) (lf 1335435) (lf 1335435)) (node (lf 972878684850667668) (lf 783718705078321192) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 65424767508503) (lf 98966650126366) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 11812306956) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 110512261111943) (lf 3293463) (lf 110512261111943) (lf 110512261111943)) (node (lf 88858040197222780681601030) (lf 1008922875703066708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548443) (lf 109962706092076) (lf 1548443) (lf 1548443)) (node (lf 12987084341976316444752) (lf 101165136543766) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11745222791) (lf 3227975) (lf 11745222791) (lf 11745222791)) (node (lf 59926403964965) (lf 5829873772398985314328) (lf 59926403964965) (lf 59926403964965)) (node (lf 680003) (lf 116561118134336) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 140750642741316) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 98966985793588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849681) (lf 6641602571436743295004) (lf 132503030849681) (lf 132503030849681)) (node (lf 1044953874296242312) (lf 14496522328) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1958063) (lf 8781623046772594769956) (lf 1958063) (lf 1958063)))) (node (node (node (lf 9463472261) (lf 70926084087873) (lf 9463472261) (lf 9463472261)) (node (lf 103914386137229) (lf 954857689941966892) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 8560027917512914272268) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1138699) (lf 3178789) (lf 1138699) (lf 1138699)) (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 9002749780780306956310) (lf 1990885) (lf 1990885))) (node (node (lf 79724123619464) (lf 3178841) (lf 79724123619464) (lf 79724123619464)) (node (lf 130304007577765) (lf 7895963151853741735960) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 135254426697816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546408279848181766) (lf 774708756306296856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 972867689868099620) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 1044953867785797712) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 1335331) (lf 11678277678) (lf 1335331) (lf 1335331)) (node (lf 35737953542185) (lf 100066832859176) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307448473) (lf 135249460641806) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9731940491) (lf 3359023) (lf 9731940491) (lf 9731940491)) (node (lf 97318121824393) (lf 92368640737296) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575607) (lf 131953073193006) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 11812519974) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944596496403) (lf 3195235) (lf 15944596496403) (lf 15944596496403)) (node (lf 11142112669538808283150) (lf 7896026202248525037592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259987013) (lf 1098963530357309448) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639370194860933164) (lf 7305658340891777351716) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 118209782145159) (lf 819740898585133084) (lf 118209782145159) (lf 118209782145159)) (node (lf 64325255864341) (lf 109961632350236) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1044953871208480856) (lf 64327403610181) (lf 64327403610181)) (lf 16577880243)))) (node (node (node (node (lf 548883) (lf 16577880279) (lf 548883) (lf 548883)) (node (lf 84122774184073) (lf 900809546275553310) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070629994644) (lf 7969876220142187741192) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 22541666230281) (lf 3408145) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517145063557) (lf 900825483422752832) (lf 99517145063557) (lf 99517145063557)) (node (lf 499763) (lf 7084360466799689891884) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 140747421515796) (lf 6510338079) (lf 6510338079))) (node (node (lf 96216999387275) (lf 3473729) (lf 96216999387275) (lf 96216999387275)) (node (lf 8560118009301034107016) (lf 8265006115321614434320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 8265096208204882935862) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 12348686392) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 3277173) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651726) (lf 7822131141761518780444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 1441819) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 7969876235535350530084) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 7158066364012550996100) (lf 17181802684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269787) (lf 900812295390167080) (lf 1269787) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 7896071241543333707806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 9395896332) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110511187370117) (lf 3375389) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1466539) (lf 116559775957036) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 118757322850326) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 3178833) (lf 9346855575561) (lf 9346855575561)) (node (lf 11068316684945203691532) (lf 7379400274593406222360) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 135253218738246) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 17044108140563) (lf 864780748316999696) (lf 17044108140563) (lf 17044108140563)) (node (lf 106114751766673) (lf 8264916049926136627228) (lf 106114751766673) (lf 106114751766673)) (node (lf 15839297676) (lf 15973179502) (lf 15839297676) (lf 15839297676)) (node (lf 62129856946257) (lf 1044931881714122790) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10000375941) (lf 17248952545) (lf 10000375941) (lf 10000375941)) (node (lf 846763051944411276) (lf 11543085091) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 9445471633052583362572) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 9597722763) (lf 3309861) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174537) (lf 6641530507245635469328) (lf 31338833174537) (lf 31338833174537)) (node (lf 12685058205) (lf 105564793733166) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 11812503588) (lf 1892547) (lf 1892547))) (node (node (lf 96766755176584) (lf 3391835) (lf 96766755176584) (lf 96766755176584)) (node (lf 130303739076749) (lf 6641602569237720039448) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 131956428636256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 140753058660456) (lf 1925227) (lf 1925227))) (node (node (lf 87421443301511) (lf 900803493190197272) (lf 87421443301511) (lf 87421443301511)) (node (lf 16308936883) (lf 7379517370382741323804) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078722576) (lf 11812167760) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 141303419347121))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 417827) (lf 900818886352863267) (lf 417827) (lf 417827)) (node (lf 106115288719541) (lf 105564391079976) (lf 106115288719541) (lf 106115288719541)) (node (lf 977398781112287384) (lf 6789140487533087719438) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9731940485) (lf 3391797) (lf 9731940485) (lf 9731940485)) (node (lf 128104447402121) (lf 7379472327789397770256) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819292335) (lf 8265006135112823734324) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 130853024677926) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3228009) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142328850567594819598) (lf 8265006119719660945432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535120453641) (lf 96766419492876) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941739) (lf 891809494249029668) (lf 1941739) (lf 1941739))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593337380) (lf 116558702215196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 78074452492296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1675403390463279156)))) (node (node (node (node (lf 1204357) (lf 16577650871) (lf 1204357) (lf 1204357)) (node (lf 119307280507017) (lf 1008895937332641822) (lf 119307280507017) (lf 119307280507017)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 8560262102494514708488) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79791760533807327459983364) (lf 3178773) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 1008911880586788928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516139) (lf 7084369473998944649260) (lf 516139) (lf 516139)) (node (lf 53332555800657) (lf 7231862348601457147924) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 96217938927759) (lf 3178821) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745468587) (lf 7896107262643771342864) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 123157516910646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 130854232637496) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 3277175) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 86871887822876) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107668906181) (lf 12349038648) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194287) (lf 9076680879959936892964) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2483101701) (lf 17248936127) (lf 2483101701) (lf 2483101701)) (node (lf 1286299) (lf 11274838056) (lf 1286299) (lf 1286299)) (node (lf 101717107957911) (lf 7822320294045380313118) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 134149814779916) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 110512261177481) (lf 3490077) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875314855) (lf 16107462768) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 792723704437309462) (lf 827427) (lf 827427))) (node (node (lf 1224988445433233416) (lf 3375445) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11068532865973856010252) (lf 6420178589958019465240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 97926681115941660810297348) (lf 8265105225299742343240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960214593576) (lf 15972810832) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 47830836387863) (lf 1008885487811190800) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607889) (lf 7379481341585722294300) (lf 132504104607889) (lf 132504104607889)) (node (lf 1949894) (lf 16510050422) (lf 1949894) (lf 1949894)) (node (lf 62129722695761) (lf 1062950678941237304) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221666949) (lf 17248821441) (lf 13221666949) (lf 13221666949)) (node (lf 10551960982613777399830) (lf 864786796906020910) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653868811560468630) (lf 94569274638376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438467608) (lf 6051207674188580175886) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1155085) (lf 3227943) (lf 1155085) (lf 1155085)) (node (lf 57728185999397) (lf 85771570872336) (lf 57728185999397) (lf 57728185999397)) (node (lf 1548445) (lf 8265096203806836424750) (lf 1548445) (lf 1548445)) (node (lf 1990819) (lf 11006509092) (lf 1990819) (lf 1990819))) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486540) (lf 7084333434206809341976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 10402988040) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 135255903092846) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879239) (lf 734173611149213724) (lf 118207768879239) (lf 118207768879239)) (node (lf 8929043885775664726162) (lf 7822284264148849655836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 972885277557686299) (lf 16309199059) (lf 16309199059)) (lf 1990771))) (node (node (node (lf 11208302727) (lf 3211529) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 1080962874132160564) (lf 1466531) (lf 1466531)) (node (lf 106115288719513) (lf 8265096200508301541416) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 9002749776382260445198) (lf 761939) (lf 761939))) (node (node (lf 11610988677) (lf 3424567) (lf 11610988677) (lf 11610988677)) (node (lf 101716168319113) (lf 6715398548333900709904) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564847) (lf 109963242962996) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 13154779204) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801187861) (lf 3195245) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015240155303) (lf 8265096191712208519192) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933703852101) (lf 738675560569667598) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057823917) (lf 1071953479344177188) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13745439023113) (lf 1080953531236483100) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 8855446047466539712540) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 91268592222216) (lf 119311307530437) (lf 119311307530437)) (lf 1675403389523623988)))) (node (node (node (node (lf 1204359) (lf 1007723) (lf 1204359) (lf 1204359)) (node (lf 119309428007061) (lf 1080950779504255006) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772796967) (lf 7379508364282998194206) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760605869320014209028) (lf 3293461) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 94905178124558540946620442) (lf 8265006130714777223212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 9076536755975767752724) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480971) (lf 3293509) (lf 10671480971) (lf 10671480971)) (node (lf 15772016811) (lf 8855401004873196158992) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 8855337980866691924032) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577847527) (lf 13153992772) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524493969) (lf 7895963154052764991516) (lf 97318524493969) (lf 97318524493969)) (node (lf 1044953874296258756) (lf 13288824902) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943791) (lf 8707755005684329529380) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630618117) (lf 17181884606) (lf 4630618117) (lf 4630618117)) (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 135802102669479) (lf 7896161313535881281566) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 6789140486433576091660) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7379454313395251101828) (lf 3440927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 6198790635077291409424) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4094074925) (lf 8855247898978539700270) (lf 4094074925) (lf 4094074925)) (node (lf 942147) (lf 7969732112650693017622) (lf 942147) (lf 942147))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 130303739125925) (lf 8264852997332330070040) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495621) (lf 131954818023496) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388457) (lf 127557845188696) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47830836371463) (lf 9664225296) (lf 47830836371463) (lf 47830836371463)) (node (lf 8855301943827497320592) (lf 95667980976156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15973531790) (lf 17180917883) (lf 15973531790) (lf 15973531790)) (node (lf 13577380161132323242064) (lf 127555160834128) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 87421510402190) (lf 963865988708352046) (lf 87421510402190) (lf 87421510402190)) (node (lf 31339772813337) (lf 98967321215016) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509769) (lf 11812323342) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9887580933094851559428) (lf 3375405) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716168335525) (lf 7084261372214724771856) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592287) (lf 8855401021365870575662) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 130852890460196) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 25841409253391) (lf 7379508360984463310872) (lf 25841409253391) (lf 25841409253391)) (node (lf 8486466154191170060422) (lf 828747552714588168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722662957) (lf 140753998184566) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782145171) (lf 783715955829489692) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 1153029265337311300) (lf 16309182611) (lf 16309182611)) (lf 16577896691))) (node (node (node (lf 13355835527) (lf 3326217) (lf 13355835527) (lf 13355835527)) (node (lf 55528894341157) (lf 864791194952532022) (lf 55528894341157) (lf 55528894341157)) (node (lf 101716973658265) (lf 8855401018067335692328) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007699) (lf 82473304375316) (lf 1007699) (lf 1007699))) (node (node (lf 17043571204107) (lf 3391803) (lf 17043571204107) (lf 17043571204107)) (node (lf 128105521225897) (lf 7822230214356251344912) (lf 128105521225897) (lf 128105521225897)) (node (lf 11806492703664705601592) (lf 117659824472116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 15570698344) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 3211631) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 117657945423896) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933166948361) (lf 738675561106538518) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 7231952429390097743908) (lf 1941733) (lf 1941733))) (node (node (lf 48929945346057) (lf 774708756708950046) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702322573461) (lf 7822176178857304195102) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 118756383326216) (lf 134704738771141) (lf 134704738771141)) (lf 16443547829))))))
set_option maxRecDepth 524288 in
private def p33673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c29b50a78a56163c853510b8cba175431d51098fbe1bfc36c51078bd214da854c6ff0bfe42a27f8c5291fe1441621690eca2071c4430e854ea2034374032897321ff026c43ec95510f943f610b80750181115639280790abd114e22984a908a943ee3798748a10f09a484350ed84d643b287cc26b084a0b4415690b10e6943de4ca888ca1eb18ac2af50f3802e004c0f450f1802607aa877c26b059e0aac85b809aa1db1c2c03682ac91b309ac0a981f908460ab40e288d9114b260c45250eb86061674061441b851e067c20bc41b0946105a874c5510c6d40ce0429032a1cf1e5441d503d89ee40f20f8c1f11d0e081478841f18406082474541ed83e2007c0f650e584e2014414b50e389be1a3c8204e7f9cfe3a2c78881f91d5d39fe8718e87040239fa871c20703f63a9a870c15903413fde01280e91fed437e42986aa91c7262447150dd8e121cca86dc31306d94366381829e8bf717ec34250d7819e03ea131c4a70942098a86ac11f005d0b1627884f50589434e277844ca1a305640f54975920e25d2141c269007a0cb414150cf819e04aa805c23920161a12866c72705893ce62748f3891ef267447b503f89ea40fa126c2370499432e2eb87ea931b26844c650c984ea0c6401750af80ca42ba863c4250559431643a885b90b6248c2a650c380421b62860c7150a9b148c2a650bf8a4601c42a7498f9306263a85ec3cb096942ee02b81a2a17309cc39186d8a16f3fb443a50b58bee42a2464c8c92167268443b50b19fda25aa49ac955126942be291854d013242b6491899f10e924ee4ce893aa1571e9c09585b8a15314a42cc90a7809a151a852c6d90fca1a12851c5970e85428638b8744a13f0044463899f10b142764ac86a0a13712f428045358a4214d270fc03d008a387a84cc99f1245425e7678eff059a3b9a84ac2690505424e03a80bca12302142dc508f84e61c8c36c80230585423629086e10af214d2845c885119542263f08684a10f0f8c371804105094216370857d0e65420e23688d3133e23e2840c801105941fe0ac81a284cb074c132507d89f221027f9c4f11fe5410682086a0a0f714ec2d65079902e20fa83bc23309c606d412b50758ffa1fe436c50738d464106281902992be258448850238472098279cc317072e0e3a79ac4ed1081188e3118f2990da22fa78fc79b0a3f2104255875a835720b441787df0df21b620d2c1a5002e06aa28ec00d000a037a17bc27100961c0420382f70539031628f84a10a39030e062801301853bae03a80c290bf21dc42ec01110be2172455c99d11553a2627b8842811b09cc21e82ed05850026032813500123ca2045c6e30505002609a80611d5a04d4032805f0012398c8208f36801304d4045808d01ae018c02f805d0012000477d8e631dd6368c1bc82730e5241b481d82c11e6a10f416e87051e1e3b5c37190290e663c7c4b6885f11920a141ec83e307ca3a2479c815900ae181481181a8913f13cc41e486790ce227a838c6290abd41be2fc8684a0db09cc38e82e9058141260058001209141ae1e984b4a0d30f2c227506780ae069a832d05911f5418e4cf896aa0c305640f7505f8a5209c402c802ea0bb1754342505ba0b61cca44cc9a1113125f64cf897ca0b741644b6491f92aa247a82cc9a11191415e3088654a0ab1f7c40d48d180aa103c0d3486b90d6234206ac23d01a90dc61bb8371096941263708733204a14da4a4c98312910a2e145802e90e72314351887312c522ee82488baa0a70b1439187271085414639382c2a09f05640f4504d862e0e541c7504b8f4e04a41c75049934a255a823c19b031200ba0cac185032a00ba822c317071d410e42286a2a08316d4794503f847204a4131503d8f4e210281dc2730e520b12442c995110940e6265851aa0531c1481450378322183a816c237205922764c1889ca06340c43b04979932a25e281ac9a1123140ce39482c2a06325e44ca891a927f269449f494391622562470c9a311c121b64368942a05f08dc811502d8992093228bc39d0a2d40ae48f8955119d40a600580010dc214d4813c733204b24644d0896ca047135c126501f873a407a810c31707151e0e38c87428e9b0c5c3c1828d06a51d2e3a586c30e99261e0478df890df21bc4c3501f8902145280ec47d1fb1406e07a824ca03309d413b84b4a02f0c5c1ab5015854203f41c9501389aa1e144184ff589b63fd2808c86f112204e2807c90b1163268c458500d890a3bd2805c16104c140261f89007921623be4d188eea00b14b434250038ba6188a800c0f705260d627ffc3f51ff53ff61e58ffb862e133425a4ff9899e063c2834ff7849a092426781a69feb0f1c2194ff3847207441304ff18dfe151a7f7c8c71fdb267c4694feb81ae04e2489c8731225259642d89650d8123ae4c488ea91cf26944734fe982b200ba7f3c23904c53f962ea860a9fc70a3c1854fe18466137c28182591fbf24247eec9a51175230e4b088c29fb711ec7ecc4c50a293f5e26683529fab08dc07c84d304993f4e26e88b7897a08c428180db12220914438c871116d3f4611880db048a04e445889a3111d092e11b81910495141e11b824a8a0b141c24685049f9f08c434484bd04853f36119868f09be095a353c0b904591a9635386750d493f2e23184db0a093f263ad84b30d09) (ReplayFast.packedGroup 6 0x1c2c87c4ff580c643ba7e8c575220126962618fd093471c2c8da49a18e1a44a24cfc07122c126761399052932f01f48e64995808e472a4c5c073238126262b8919493071c5c8c5496980da4562224c6f1089125860a0910e92bf14a4884495580e2440a4a9c07122d5022e134808a92a31bd485142438462090a129c23304a509661198258850309a4140428784d20a1a142c269050909161188244848308c412045318a4214c2299c5210a6514e62908538929f116c7fa42578466095a12ac23304a90abe13582ae854f09ac153454f8a46153a155c26b05550aa613582a88e9b0e543a649158afa418a462c915118922e648a88b8915b24544564893922a224a0abc96102ad241e4b0895e90d3241c434487f920e21fa432c95510c924ae4aa892a914f2554453488792aa221a448c989112123c64ce88f09203268c48048639346218a481c9a5120523ce4d288f2929b260c4cb4933932a24ca441c9a1110521664cf88588fbb262c3ee46c192d21b02340c9530d0124164a88680920725343404901929e1a0224fc905093d23fe480849e912b240c24f486391fe127a0abc89502ad0046431801090c32184008485990b20042432c865002121a64348010a29301ac8a550eb844243aa896c071225911562958454a1b315cc8a442c584e60b12860c27121b10a0e3748282a10f01c48604e1f8082387a132c23904c9178616b908682c708ec0b1432184ea0c82160c27305810afe13982be849308dc124424f846e093a14fc271053d0a76138829c853309c414c429b84e20a6a15ec2730579157e295855e87af09dc1eb452d8a5a178214bc271052d097e11c825e84bb08e412e444b8102112a31ac7250c690236040808ca0db01f4836507989e641e281dc0852075474e38590eca3a312bc255844e9dd70b9c0a18eeaa39f072401751cd85ce050c05f51cb85fa47260a280ba821b043401750ed8afa43b28e3c21505fa3baa8e2c2eb20650ab6385826b20a20ab21adc07704e60b9c1bc82c086ab0d54252835aa387059411351c185fa050c05d51bf8f561cb2883c78b0d621cba882c1432241418e02191069ffb1c1c828910491a71c24469906321b914462778ffc88071444201515787b2069a46ec90711b9248e168915691a709ac29188d312460ab42a7841d0c2207ba8dec0f10b6146ee21a84b4911b26544468106a37342c439851b7809a166487e50ed80864214812910693370b4487648a9933622a28dac2d1013e41468588732889709cc2259050a223444439842c384e60b0c160843506e110fe139843ea36717bc4ac8939934624e2883c5210dc2441a8d8c2e5206546be03187332326466a8d6d00f09f9465e2919196a357422434281610bc146a61a583c28a6f148429b51a78dbe1cca8d2c26b0559455e135870b22ad468e26884b4a25309ac8a583652251431638490c4a34304bc04c50cd810209cc22590cca33f1c242a6519d8d621cc2819c2732065466e01a820501354666090802ea32f18642a75033887a40ca8cac6df21b910fe393843e92eb21fc4ba8730a32725d443f51918f4e3a228c7d0b3013546360a981fb038945f610d917ca1eb020c87a46358a56020c31a855e91b301b446c518b860246128c4c301226d00360068108a30f192c5bd51858f8e1d1a4bbc9a112ed460e37585ed0fe5460612881ea9113267c4444981932a26028bfc21d22fb0124060512b8dea44aa8bdc0c7021144ae300912a91fb269447e849ea27b1c6c89e517982a607ec2f4804302f945de19d8146a2eb45748a55173a2de025a8b0c61922c145c6357854ca2df21fc483892d0a97148c2a551618a4645828b6c4d1082145861679160838f04040e351618e2a45848b5c423225945a610e80490179251e491899f128e1952892c071224a44b28b3c2732065459610780c0a2ab01c48aa5125a24a23724a5c1530bd2071432a88a9120e252a8b1c6f30f8a42822a3c5290a8d458688b854ea2bf15348aec10921ee249a89fc7190e89246648c89a100e244fa8a0c59b2281456e02185e902a614dc0e289171143267c45051598d6e1abc8abc4230559100e201848aa2ab1c4488b809f84d6027a8a9c7510ec545463f384b484c30984867514f82a6071287ac71b0a56164487a506d86f241b2367c6cf0da200ba881c523085a440c8969117a22e24aa89ec6f5227945363178684a0e314ac38c859120e1452e386854ca293019438851478fc612d2224c2e90f9a1d12221c443089212d28a2c58d0e8d10ee21b843b0969266e483899a92cf26844b386c0a28709cc16151418dea1d2289fc9252181449e8938096a18f09ac031809f8e26431a04ec09d0002027a89ec58d0e8510fe21f82c2a277148401c8536a0c30844830512b8a5244aa89cc715215d44de3e3874aa26b22c445e5133863e12d2859d0b3123144c612381a8a25f00e4886512b80ae44aa896c26b0e2a0ab2046c71d011944ae2cb8546a25324ac88b82aaa24f21fc892c907125a4302388c5230e22185c2a7512386f641b2890c22105fa030a88fc4f9204544764b98732a1db108c1f3908321d9446e00980230dfe17fc2a343498c02068a19dc349067612d288cd0351249445e4aa88da90b7216c48b51158dba1cca313c6270d09444e3999111a13225aa887c349048e435a886c5210dd6)) (q (ReplayFast.packedGroup 6 0xf9c0d78981018604b450681451daa2dd40339087124e43dc50883e7036e34ea508caa3020d283636d8ea093033b3c0d783e70db60bf41638ea11daa3b348f88ed0835f0f9c05086db1dae01e48ee8981018603040968031009a011c02481ae939f34dc7cd8bfc83671eec7be41af84be3a8403389cf035e30e450881b3141a2a8e0648e22835f019c76d8ecd035e06dc7118ed304d62a8c06491d8939f019c4e78ecd1c463b7c8fb80c906ca222c0844bfd968a31c40db8bfc9a6f2d1463881b918c126061f3807923ba11548eb8fa71dad235e7608eb51d8a01a41b287b30556235c7f6898112d646743c548618942115a39bc86102110f9e0508d370e6e0f9c3388ecf23d61aaa69bd18b0e6d2c5e38587151f391cde76b91e922b515ae38c874887cf3b5c2b5807922024752050ce5d162e1cdc1f380a1008e1b6c69b91e504422c7c76a806b23f6462c7688ecd0846421c38a892d11ba3b3c1578365226e3b7a8fdceb7231346242dd4d37808e34dc8f28077017e3d9e1738ece9a7324cc2e64d3784423d9a668c4c90a0d2c5e72e86db07ce1cdc58b91e501412c5e76b85bb0d52097c58b91fb020247d46688d370f32171c69c51fba3ea30e28f8c42322493e9e7d38ed0a3db3dfc74a8f8521da3e0a8cac3cd02c51cde36d83e700f24774881910108aa028476b8737232a47960a28ecea32b01e48818455008e47b28a0c7990e950f9e76b83e72281319e3e28742963f0bbc03b80be96132c240e08b1e87cf319c37a83e7232a16ea1f3c6db1dae01e422a910122060f9c10e91d487cf07d48ea8221215247ec1f35159a2b23daa1f3c41708a63ae475a83e723ce33aa050c0a10b5947668f2908c941b041c5068860a283450476a85631da5450603c910123b1218687b886090b700fc846870910b53ea6173807722513b26499891a93473b0475c8ebb1d923ad4370806913451cde7d48ed0814339748a080a10dea476c8f8821d044242a476b91090b76260c0a58736a3e3028437a91411dae44248ed86db0b76260c0a58b168143450436d91e9014247c21f3ce811d720f9c76340a1843a088485485bb1d423b5c88481f50e6e02cc050814b225247ee76d8e831da23b844cd8ecc8e6f105c57e8ed11d060f9c77047358e6e1abc39a51f1a3d247c410d8ed72212450436d8b17016602840a585bb23f644a476651fb9daa148c843892523ef01a41358e831c463a840a9803b019221728f8ced7221247a48a091f100ee47dc05991f9a296052a8fbc6db162f2c5c8faced51db2186475051f1a3d2450436d8f679d9a3b448f88f67224a3b528f9c6fb0b6147c62118ea0a3df18147f851e980f247a28f6c0bf1d9a11e47508ee3085a34328f5c7d10e95476e03c9100a39b1c5c2dd5141a39a01e40518c670b761c5c8a051cd98ce440437a85bb0e2e1d0c3e085b09f3713c412e4e99930616ea633ced718ce01e48ad4c679dae456c74c86db1dae11548818c6704424752633c4531da23b348f38c671ecf0b4476d4e999dae3a642a4915a9d333b5c74c915b22060c1c11091cc9d331b6c76b82fd05ce47a40fa8ebd1f363e748ed8f67043a42a474c899b1f4147a68ee85bca3cf108c2128ec8a36b219446d5171a2e214d236dc075236a1b6a8f2c859122d478e00b90eea21339740988e228db71b6c00b807521de01d48f18215042e442476851e380ea1b6c00b80ad21dd478681291de911b223446b4935926a25ca8efc6e10e614776390855ea3b73e142b68f80a3b33b6c2bc8ed28db71b6c03a8ed1042a03048ebc2fd1d9d475676d85831db147367b885831ee5472e88b912ca383112c76646db80ea1b6c87e9109236b44042dc519593063b3a884ced91dae3b6c88485bb232a46ae8948ecea32b160c76682d118e9442676d858322111b6e36d918b86023b3a8b0c03b12a317a429946db92a201d476b86db042e02f48b08ecf00ea0b9c0a28e5d21de3b547668e2300d605440ac852304d6421c0648e83124a45ae01d885c8db7254403a8ed70db63b6487781591d06081c5ba46dba2c20b1c0fa820f01663b6472e8edb1daa3a0c035870921da153476990990db625ac39a85c71631458603a91098abe18d488187211f5339747d3cedb1d9a3b8c7d48ede92a301d47d3821712a232fe0ac90ee92a301d465f8fa7042e44042dd8717221243bc0b08950997f3b5c7d38075042e02f465f8459060e440c8adcedb0ada3b5265fc21708b201d418082e7076a0e7c72e8edb1d9a43bc2b6857902b23b547698e830abe42a439084171dc23b7c1f387b306ca32fa7d3c45900ea3b5c7d3915b220215ae76c856b1da9456e18391031f353e9e163807506020b9c7cd86351f4e160c76d51078f920eea071c0e3005d409e01f86e1204e42327cdd1071f3615b47d251599ee60b447b0514b8b7644a61bd910f8e460b024a8c7430cde2544379860ca2131f143558670a0a713e47f34fa980d21ecc8294fa79cea3e947b48fa900d23e9c04f50ef83d607bc2788fe69f4f1c2c03488db12563e9c7cd856d0a993e9e7f6896b11ae2604385855f0e4243bc7d351078b0615ac7ce51038e52157a880c71b0abd43e6081885c8db71c242a68929213225244b5865921ba178c36d8546a1df1ecc1b29106a14707ec8ad5063a00a46aa4a5c1fb12950b0e17282c2a0a7) (ReplayFast.packedGroup 6 0x24a44528949231a195c216869d1dc63b9441985ba836706cc76d41c7838e0aba30ac6dd0f6e1cb20d9c09f036510de0348fed2132248c8438ebc836702842b08ed700d23b54768908705a242644d0915512d63b7c77187350f7620cc772409f9d9a027c72e4109886e07ba066c06d1245027e0508593014e027c76c80a100f2158476b81b3019a26548848edb00d2388c06486db007e245c48d8889110a24cc08480e10b9617341ae83230d3a1ea41dd81798a263b920b3d1e301750336050821504363b6c034826b03ea14842b08ed702ce035c7508d891b0a3a0c02189150bd2054c48b891d10b222744a480cd02f1059e2b08ea11c46059c74141b38142163c76941af808e472204fc09f1db5059e02180c90e79027e0b3809e82f345e40bc86590caa130434482450d2a185448188ae82cf0b44768409f8142163c03c8593014e158476b809f035e26540b38fa51f1e273c722416780f226540b38ed303663b6a39ec52102a617a442c89170a6506ce034870b210a25b44b590351fda1b6c1558e2106ca22347258e4d1066442449a8e4e82cf01e44ca806904d63b4c29081671c8e04c4064803f0366245c49785330b96190c3268b468367222442c810702a246020b3c70b0dc2421487682ad12da107481a906102cd06be050858f0b2607d405a821b1db2158439e8ed6813f02842c98ed91dae02842b0858f00d2164c05381b3013e06bc46b81451db61c2c71e896d12d640d47f691a512e21b6c71084231c7d25c675d84231efd235e0d7809f00f201a405d80491db61c2c4b890b11c7906be03c8cbf035e2d320b3c6db1c39027e04f89a308a6059c7bf8f8b1f0a22363708ffc82cf479c1008b42813f01e4034826b02ce051465f8bfd035e22344e28f911f56391c877809f019200fc0a891b4911b1c2c0348bfd035e27148778151111a260487684251d3d2236034826b1f2e3a5c720809f019200ec8da416780d201e405d8017008e01240f581ef04a21074446898102ce391c0988abe83670284034858f014e158476b81b311ae3b6c3858e3d12d63fb476889231d4125c63858bfd12463aec8768e8091af02d40fa85611dae083c39ecae71da63b6c5518e82836701a42c7856103663e2c7d58f970e16260487691e7041e3a7a0d9c58f0ac206cc4d18453085a186c63141b38e2601a42c785930ac2083c8f684251da6260476d40a78142158416380b9014e06cc2ce85950602166c39e83031ec23dbc7b88f6d1ed645548f891251ef63adc20e81ef103605643ef8e930c1e17a41038b7a8367235c0d98f7292ab06dc59041b391ae028476b8b67058e15844b88e6d1ec2019c7b78955210e26847bd90991eee25ac41981b30e6925c616385610b26163c7368ecd00ce1c2c7b88f6d0dc242147fe82ad12d625c47bd841d1fda252439282ab20aa0d947bc8f770bce20cc7be869d0cb206e43294b6791ae028476b8307058e15845b38f610e163dbc843909912d61cd439991150f761b7c7ba8f7d10423de25b3c0a7017202c416385610b26163c5b38e571cd639d4738870b0dc243b4729815920c2107423882ad034e178c8244b67858e3b347b88f6d0e1601a437090ed055a107475b90611d25235e76d88d705fa0b1c050856116ce39ac737806d0e16248c21188db12560ab42b086df0dc239dc73890a90b1e39d48cb8e7296cf235c0508ed716ce3b3269bc54d0f6644425b3c2fd1a6e2d9c17e8f7f0dc2370c3858067058e158439982ad1ffa25ac20e8f8b2132421c7c087251d292d9e385806701720b1c2b089230846236c7f6892b12d6421c5b38eb50b2626047c64b67835a08048428e3d08a63e5c30d8b669d6b26047c74e3d8e661cd437087b30f7638f269bc06705fa0b1c2b0858f0b3234dc7c08f8312aa421c4d091251f1642647c3841d0e3e25ac4c490551f1134de38584231a6d235e46b8e5c9d3725ac508d099210d235e17e82c70142158476b8a111d823ad475c870b1d363af4843912511ae42648f3896b1d7e3aec8ef87bb1d893afe2b085991d7e262439a91151d8e1eec76188211d953b164198eca9d373b0475a806905fa35fc16385610b1e268c75d87251302107474ac6851d231f9440d4e438e12153437091129c7b3e544198f989b8f1b843994a11942216e269bc069055a469469b86df11b63fb4495896b210e1cd47d087bb10423e8a69bc069055a469436e88db1f3e24ac8434a118142029c05c85610b26163c5084bfd9f0a1c2c8f64a11858e3b6c5088ecc954724542f4891d206a25244b686590b8e1cd2508c06914223e3c4c0841d03de05846e3868494231c2c0348ed3130243b420e81ef02b23a0a506ce431c7a390484386e1213225ac86e451d80d203240989087224a249c20e90f703da0944083416782ce28347b18f8523a63a520b3c5211ed23a6c7228fa504d601a401d813101921b6c48b891b10b222140b3851c941b081c7488e1d1d3a273e385902693031b84156488d9f223d9472080690e16469409880c9111924d63dd869d0b9e24d439a41af9d063b441038ed8814306bc03b80a11302030c0608047139d216e7c28e3f10b63dfa4e7d10323f126067b381ae8317062c0b146db807e42320d7c1af1d9d0f9e3758536835f06bc8ed9188835f397436d83e7035e3adc0508981212e273a0d7cecd0142))) (q (q (ReplayFast.packedGroup 6 0x3b56315858b22053b4e178840705393b2e02c85469d9300cc38281351d8f1ecc4bac97501313b1631286849d8724d41424ec190fa447275fc209013934de3828d369d7b015c8f74b1785c62c5a75dc2f90dee3ae6202829c9d6b0f9475a4eb78de61d0a75ac6ed05093a7e37785348e1b1c340198135215d3a7638d87469d370f2c2284e97a0ca11b249ac93502f93a5638782aa9d27284443a4e838dea165c3a44e8188a6108c6304e77810a0b0a73ac70f00c604cc1b28099216e0aaa739c71b0b221d22738c081162d39be73682c30d860a7414d83f506720dc425a8439057939b61a18401052d39ae39482c09caf0ce425a4e5380be45248568096869b10041a64e4f80ee0302440c88101c1393610b90929c97010c1f182849c93167402582fb21f9391e03684232349391649d89049c831c0414e495592aa25b271fc3cb09de114271ec6f70b2a388638d87489c3b065c7f24d89839a058a6c2c075042a030269cc2fb009601dc58b4cbf8dee0a6a633c0450dde2ff41f18c63924221ac1424bfd8bd214da5b3ce9b0e610d361a68296968f1c5c6334b438dde42548158536962f1c7437b8ac9a2860b0414e851105352afe381829a95473ea42dd4a0d868a0a6a4e7c1fb138b172c30c8946934701d410a80ba9343012c14b49818e1625c62f086e320b525be03b82e70175255682c828492a301e42ca80be926b22744664931809a166c05f492f899e141a494c73112da248e81a853492031b8c39948d7925625cc42dc70b1b8d1f0e0228537050a178c8ab47c18e160b4c155465990c623d4219465780c60b4c8cd465596422c8c3218b1c821b056408690d0870f0e1c8874653a3c21b6a0e1c15303f2070a2e5c06f232d000e0018e5c86830d040e3c757038d10ee01f843a8b93238c44a451d8d4224044ac443b8b9a24c44979035213245c2201c3cb08210cf639382c082f30f4c8654167863e1b62050d1192291000e19e817900d63b5c00180a100ee158476c859d0b323b6c76987091c861b842a682c721323b3c4b5912902ce1cb219ec1790a92000c19e840300ee452c767440385de3b6a19ec64102f23b5c2a4800301421584395859f067a1c24035854d213225ac30a8403221216a476e44038e1201ac2a6909912d61854493893308061ecc39685cf0dbe1a747708edd10423b92201c07723563b7a19ecf67000508fe3ac81c781a20c820bcc0a102f23b542c98ed882f3000c03b80a10ac23b5c7b381791d9e442476a9129035e16542c791671dbe07d476d8ed3083a1c143d986e10e5a25b44b7903512662454741820f1d42019c2e486e112da25ac81a88a1211a14c40028643038905e6767800300ee3d9c89481790b7602842ca8eda8367409439641799dae02840018f6700ee44a40bc85611daa163c76f8ed30e0a1b843968d3912dd05e676b81678f663b7a085c4ed0a3502ae38b86f10f821d12001c0031d9d029e76485cc800739747668003014e02ac08541518f8e4282055c0a10b3a3b6476b80a104d601a42b09087125225240bc81c7124a220c81a85230b2a167419e81670156051471181b3019200fc06f885d0a6608fc0a885e303450cf68848047035e007c03a8ea123ea0cf432b8653040207ec2f185e71da23a0c0d384091dc10cf634e85c71dca1f446a641679dae02842b09087124e24cc0bc81c70b2a16742e5816708063a848fa8ed104022b220e3c5610b2a167405a8ed903ea421c49688dd1252229449290350e2a01a419e84371d06086c1078ed11d4247d421181c6886f249481a82ae867b0cf41078ea10c322c8219ece83055f010c4a841b39d06458471141798b363b4a0b3c07502cd042e05080030b2a3b52001c0031cb9027e27984b4800706cc04f80a701423b5c32a859f1d9a158458b8ed5210e42644b58437000604b48848edb1da618543708edd0e5a0d2c3d487bb02f20f0a001c561162e148c8438925125a249c87b909912d60abc76d8561210e42644b5892721ee249481a8069162e185419e81450876042c083835d06ca000c8468f931f2a0d2c3e183bc887705141108acb12aa3a8219ed087124a40d476986db1c450abe11088dd00d209ac03a81af2212196430a82af0216041c1ae8365019239046b68e491c961b843e1872d0f76393c289848b07761334244833d08750abe81a806904d609440f581ed21a2054420e82af0206217428e8e410086387228ec6db00763a5a21bc51d1db6421c49688dd162e3b44034843712463aea28ed087124e43dc496852300d209ac03a8217035e442442d865905a21474506488d8a261f241e046958a260f0a21bc6e105a21ccc4b6896b206a10dc36d8075042e06bc50646558b323b620d9ce5d1d9a028404f86410b3e029c58b81b30caa3b6a32cc075035e391c064810704a207ac86881511d3a00ec43446558142158476b865522123b5484385a921323b744b586148cab3b5c05085610caa19642018ed5210e249c49985ca8807116432080a10ac23b5c76a869d23ea148c8438ee5124a144c34a81651642100c6968145049a14145fa890b0e7b22c47e746959d423a0c8fb81fb028a2b2232cc075035e442476a8523210e249449390f700d209ac71180c9020e09440f590d102a245ac74146558142085410d81f500d219042b08ed71daa3a0c8fa8ea1210e) (ReplayFast.packedGroup 6 0x15c40018d8b0e3a11246c840038006365416382c90ad51b3e36782d705a23702367cdc3059a372a2b8c003058e36546d482d70ad7361c93a8d9080070b1c341800303ea086c110821524da15ac139843f1ae218ec92486cf220615c46be8d9f1b4a35ec6cd8db700de1c42367c2731ae20854110821b047608f42b080af0d9e00bc8a1852b083a35f46cf8d7b00de366c6d286191295492611082150d0610fc31d8f91248d15ae001821504420b1c341924924ee1bc42ca856b1f2149269249276a4db0b1c039807700f249b493bc2c71b2249bc93a8d868007000c6c8526d815616fa001c2c724ea000c11d82391afa01d40f581e9088210f46c3926f0f9a49b293ac04b22c149b63a586830b2a167431b4003a4da000a938c12b0b7949b602680470b593a763e686f11d39000e0d682c724da36444c59271018206bc00185aca4e749bc6c340038d06166c2cc8d710b1e18e4139926f000549c603c8d91131616e2937cd8b059a36a2936c2c71b2245861a39160a4d742cc8cd4ed38e023b4a934c91706ba49a2920c60524813b0e37683eb1d8549a67f682aa919323242f05267809e03ea932c5ff1009498e11d823d04e602140175261a25216f292fc23d047204ac1c085b6a4bb03ec92dc0530b55496616d81fd0139493e1bc807d2252493a92bc2cb0131495621e82bca4a7362c1698da8a4a31b741698730a49f39ac2db4ec99fbe1402735c0851cd5378648584fc9bbb161c37182d91d913766471890e8e1b15bc38647478de21d1a4cfc573133d37560ff86190a9d15c62b8924f0ace15f46f045719baa37742b88dd8a49f378c2b28de6a49b40ac29a524b8f961d126b8c23b047a14a4026802e9adb08ec11e8d6d20be35c2924c2c7248f02ac2db4533a06a21740b58532a48b42cc299456b8ad618ea6b8c033007235c2176c71d05d91c462f4871085db0bb43a2508ba11603826b6c037006635b21c8c0550721490e43b8094a2bf01ac8af5241881e06a285cc75521711c1e43e89730e0e1cca91fc29306a148f61f58a78a4770b3c104809a8d9f08ec11e86cea4731eac3975235a46a0a0a91bc06103ee025291ac8cf10fa00226e2c535216602626b0cd6100b201346ad4d619ac2012c6e252338d1e47da8a7c611083a01840fb914ea4631c74160522f8c521142916c4df0a01420638490ae928f134484047118c2e251c3884ac98e520214564522b880e0a62914c2b108f20c32913c64b1631489637d86f90c0d488e47b890ca4431a247ec521fa05e013c8d141e383ba078c017521d8ef2486e29d85aaa43318f431f85d50ce50e462078390a42f0c741c752158eea1dac36c52138ff61ffc36c521189e20794811520f8d9a1b0c402520d8d1247ba905c4f103a20972904c1d304bd481e0e99022a40b135c3bc883120de16aa901c68923de250c35052018d1247bc4a186a2a3ff22ec35251fd8d4a04e4449c89312c5024e049813ca3f71bfc75e854723f303d412751f784b20cde45d86a086670cdc2488332a3db0e848f651f581fa16fa8f7c4c301b609128f6c2b1071947a626b882ca3cf174c32285f2a3cb12ec88e43918e020a7a1c6c39109560e328f1c191049145ae267916aa3c3035c0a351db8562114a8e4c7972391460640b9180a3b3064430451d7856247441c551d5908a1aaa8e9c1d70455472627b8840a36b03c481751ab90961aaa8d1c4d70a0d46860788248a33b0e3c172839282c717740b1519789d20ef28c6c3c50969407e274901ea317132c417518980fa0af28c0c1d908a145c6276884d0a3145ae0c7824ea2c31bf414d43a389d20e8a8adc15d22af1f942965155898a14628a5c6fd0531451624e83eea26f1c0437e8830a26303c4816501d873a146a1d1c3a3203944761898334a227135c417477789ae092a3b6c1650be10ae615c90d281db1ddc3b686d881cb03b4072802ea223044406a510f81e644263c285b0a1f31bec2a342b5856a1132876c723057d24f62ec8162917322e449e50b790a61ab2858d02f069620ba849c28920ca20841a950658512104a7d2c4c7072e3e92830c5d50c71415625484148cc319843545049832e1052813c07d005d3ff63bd882e9fd303cc1ab4fe5a11220127ecc16d04853eae2ea86069f4f06742834fa589d2146a7d1c70105313e86273846f1fb13e7e02a82969f3b139c23b85188a9f018c2b98715013642b42a74f99841e43427cbc6f71f2b012c14d4f939f2216540ec80c09f2316548ed4f8f8dea45127c6ceb507ca3a5a7c5c2031c96232404e4f8980f63fa27c3c71505553e1640283cb23453e0e0ad83d69f033d8c25a4f7f8dc600dc43b887520b23fb404582850f8212fc1898f7a8013026c004809c9ef71c2c03187c11ef646927bec8e906d93dee1e384e106da23ac44a4f79a31e44321f3c5ed07cd3dde09690ae870f01f41c34f7590fa25cc7b4c70b0e65038e0278f69035240640714f73806a15fc5fe4f7180a20a6a0e1c87511423fb443b826b1c8e108c0a986bd054e43e40e14ecb8e063b2a7b7c8c905093aee02a8eba8f871bbc3e147e38fc60f5a7b6c04f0a52181401780e903513da6027913095931c0c02c8ac888170154205829709a643827b3c0550e02103c14e4f65806a080c7e84f638eb20c827b0c03901353b8636986c510093b76019805f2341)) (q (ReplayFast.packedGroup 6 0x13dc82252c9879e12d2963cce50202313a962c6c70d86206a961c97911954b0664192bf811e2e0a95ecfdf09f9395e26683f51cad4aee01281ee9fdf3fbc14252b980e6097a95bcdf91dce4ad603b82bca567211481e4fff862e13346c88fff06a14ac61df8f08a55f034c19052ad8a76199c30752ab81ae16c2954c4f910854a9e0ce824ea54b1e8c36c50378cce14ec81b52a390221b62950c5d70c0d4a7e1428fef2349476633391d8a53b1a4412c529b89a603e41ab52998f3a1d6a94bc90909f94a5627884b4a5270c6c3ad4a0d80a22832948c3cb21b13e9e2678fa6a51f07043488256a51b1e1c1b4528b88d61412944c4af06b14a1e1aa8359062e0f02942c27906654a0e1b688e7121149ee3c787930db1070e03681c28877158c21d4e6f85be39ba931d27924f5367e38a8d9e9af315b46bc52518e16494291dc2370d09481611b9204a46f018c91d5235807a48d273bc7291ced45d603591749a6f15b469b4e7185c639c2329c5790ca5390e2b38e429fef00547fb50038d1a400a6e9c7051ba5370e9318dc29afb1bb46be518189e64602858c035246d419626a90b09fb313047ec40098066002274fc4cd20c9195e2c4865697fb00f474f4b43808a2d0a11ac04317f904260af810882af08d40ab47dd903a1f724cdc1f913354a060228e9e8e8f0ba43a34f8780e23e1a915c701245545c626591709f1f1c6c7c7512f8afe44ba1f3c04307cd3e6603a8f98869b01441a64e6d85e239b276ac0831da925860278960a03708dc80d527f8992092a0adc3ff02b5498e2959262957f016455f4f9785f63e5a881c0852205430602c90c0a4fb08dc26b88310efe1dbc34285db0db149ee83e90ff1fe61c7c40d527989d6481a8a2d145065d411e283824d019e411a93bc4d1032e200420a52758562434a936c4bb09f9498634591eea4a713d4094825ca49f1c94317855ea3e747cc2d651e381e2478a925c68d0d121a82311c62304ad49262308504a37f133c12551b98d2206dc12b51838c921a928bcc0fd04b144fe42a9038a22f04647f350038c86400a87fc4f9107d43660e884f10899430e3ca907ca12312bc251828906a5409e1c5838f019e409a815d02b0b79415e02b85fb21f140ce3c2882ea057433c03f85b69f1713dc3cb883c9c97136c18984fd093e37ae20f83669bcf01dc17380be9bcb012c17991609bc700dc3718fd082b7056c3f147c180c61f023e1d03520b21f0a6e9c6dd237d37367c886f51b9741748534dc9808a1bbc29b4dc38dea1634042854720ba44026e0c07502b2083c0f74d9f8b96445c7234d83836e06e46154d7f9ad604bc6ba4d7d87d60a126bcc0711a6d35de17884149ae746e41554d7188460ab26b4cd911b56013c2b54d618dde35826b3d035211935860228d60945308ec11e8a27145200ba6b2c0232185358e3aa84a7129220cc0d54d618a6a40ac84a4d5f9ab6080c87f88ce9abb1bbc7c54d5b8dde392a55dcabb158205bc5674abb82ee05c455d4d55918e22840e24d5382e20a124a5c5a91b55252625684b10d061fac410883e8fb31b8429a400d801a36421a7c051069d10fe378924a801b36ac21f800c888301648b0443f8f9a1bc416384ad227e02ac421400d9b56356c00182c7047608e44a5800d04f21bf48b0834700aa48ac009803105320f6421f92531ac235946b18d531ace1b842be8bfd0bd2247444e8949131e45e48c18d550fb235a422081e903e607d482b443f9b560034163894b22c2004c256843f2252210a006c00d1b851c4603e8710801b000c6c18d5d001a004c03e8d771abe04b4097856b1ae5357e1638d5b1296000c6c18d5f1afe35746f3800d010a378c30c85731b9200dc0ff806122e500361638d5b1296000c6c18d5f1afe35746e480371bce07fc0308683087e37ac31d8d71001a21d404b85610ae6440c6f1400d8c3607fc03082c72132222445090d91bc639ac8b3835d06f210746bb800d038935c60018d831aba04b43888d77026637926afc23b0d0608e4040844b087a40cc31b81f29abb0b646c3494b800635746af894b1ba5357e6af8d711ac9357600182c722c2357416380131b3d356e1638d5b22c2014402c85ac9abb35f46b28d5d05a2357a6adcd7900060b1c6ad924f1b96357c6b88dc11ac9372e16380031af2356c9278dcb1b82374a6e5c2c7000635e46ad924f129637063a385910b71356e6e08d5b1aba0b246af4d7980060b1c6bc90911b963732848c2c7094e1bf41a3922b105a1a563e786949b9b0b1c6c1924f24c242446c1456b846e08f42b54d79858e35e40099161000637346c1808500fa16e26e6c2c71b971bc46e64d7980060b1c2538d791b9645841a3805124561de44168513248f0eec08d81469b9735e41638dcb1b9b39cc9234dcb858e000c6c18d9fa252493c2de4d7980061bc437e8d789b0737346cf8d649af349b46ab4d779af20b646bb4d7f9b060b646bf4dc38006355a6becd7d249137066e182d5059e37026e1cdcb0596370a936cd8705b236a26e9cdd305b2370a4a5c2db129537369368dcd05963722936c2d305b23702924cdd305a6372a6cfcd5d059a356a6bec2db059e37326b8c2d705b6356a4a5cd6505aa37223a3c7cd0e3a1d1a388c23d04720de40954571841e02ea2b5c34b01f50d3e37e834f0535112638e84488007) (q (ReplayFast.packedGroup 6 0xf2c268823903a212d412f80d306421d5c096925d0b610cce23983cb230221141998bf9219a32de25e850312123f745fbcce5189e4c246a5433389e6134423983cb0472074486c9019096a1144393831b25da3a7c8029212837740140d54093a666024c199903d025a11fc0dd83c313392a1e06d8e26933b3644259c7a725f506ee5fc84f708b22114282890b116224247ee81f5097a40fc96b8317064613441ec90130f0a2004203840907f20d647fd80d71b56361c6bd82450dd2010433a868b050e343c62088cd04ae22740dd817c8667024c9998ce3207a0ccc5fc84d1108a2fdc93b84b31b2212f427b9019096a0c447f1890b0a06136c96b8a871932334c06d88b511c60cbc13c84110306064c99344b3897a4c1427b90ed047208ec25992d70a061e9c48588b1196e1044138828f05ba2ad44ce50ed897a13dc25a831106e63f8c48585031fce4b5a848c28f08213f8e25e88b111c232dc20882791972036c1974bf7879a12c413b84bd260a211484888210ede1dfc5fb92d70a061e9c48590050c5e22c42df8cb7024e0a3c20b4bf7879a0f3c25884af04ee401436c87a305664aa45fb8719015a3f8a848c3cd079e12c4257827709a220c494c8801232240143429213102614b2199c33317f12676093839286670ccc77a475389ee1e8c1c5872725510cce42285051216267409683c3108a141448588b1097a32dc47089090ea61d74410841704f232e406d8332996f05940cb8cb697ef13dc80286d9023a1e8c1c94753897a08c426884f71b2a20c44008cd309b61d4c25a837517ee10440b28cb78486090434580db19552fde17a8f151e2e1eac789475389a220c416383d9078a0ff46cb8f151da223f43a986e9064e4d324cec8e11162134465b8bf7133a036c40081972509338e049903d17f20c5c2668ce31dea4c1484987852121338e27b84cd072a4c146ca8ffb19c620040cb930f082e45844184ce3908a141448588b1097a0c5c2668d4720261e1434583fd048a035c1ac493581ae0912049d333126a024c6728bf909a2338c45a88e31972036c8f28d458eba20ba671c947197249846a34cd399324984687499d996e49846a24093825a0efc876847f01262f4c5dd899d1741024e9658459266e243c448890b116211fc25e935319c6316464580db24c2090466b81652672334c2e28092a6a704b41df84bd2596116499b890b11c222c423f84d126aa267464c80db24c244749a98d0e933b2674151918926af4b1c72f499d933a0a8a9aac4d118a6036c1899261066a31dc9a9c75d266143b65fc8845259612f4281890b116223849a992cb108a12f4281890b116224241188cb924c247bc1898d470cf243b29a9c4d11916036c930824119ae059440092859062105c3ae9284a1db43b447e533990024ab2876c3c524ed267627c90ed133a4aa249ad333099a40cc096933908fe0f045fc8459108a141448588b112124b2c0fa84bd1b2608c4266832307b2404c3c2840708120d4c1aa8f011d9e3a1418880d70dd2010447e8245050e05543458934a6734ce49a7c4cd20654ce699c8bf8a69b0a049618766a6732114096934f269a0a2496584bd0a06242c4588909099a404c3c2880126720d6406b82450cea1a2c66b8c4126a304047f05339862212bc2088165048619e43458cd71a1e4ce4620534fa69e0a2426684f9047240643c2900526a212d41ac83cd01ee4c629a8c4f9095e10440c1819326314d3e096934da60a0f0477a534b86a6101c4185349900e439a999c84926664d1e27993458f2a2102999d3332687212481e534183261042999d333267f211499ec4d126694cee3ca884109424cd299cc10125454cde27e926d097a2eba99ac779105d4cce9658bf9097a13444248503128e242c6a388b124c23ff465c5331900220c2997c68b04894cb607e85bca65731640808c00a65301cc03d8224a64f04747f35325863a12d20bfc1d70aae18f20bdc5bb22ce0e4a002c17f000a05ea991c279082d4c8626f92f6a63f1e5c83e525383a6494a826c7a720994c766c88510a6370c6c25a52a384663f7447392a311f9473e0e791cea63343547f3531781f2093a98acb9302022eea989c4f901fa3f9a808d0111181435609290d4a333139412c4127824e4662988c23b079a3fea33dc67b035a17cc320822a823b048c08e530f8526064c20b530d833247e2985ce7923123eb2984c10109ca4a72976d0d903a24bb4160530791c622d2982cc8308c2345a981c11f06414c0604082c08c8b19146a352ff830e066401752fd846e4bee31785b6a5f3345c2318b82a5ef403c28152f583a2494a979cc4f1a962e0c26f91b925e33f7c28152ef9fbe0962866c4dd09be30624ced0cd133a4bb603e825ea5d7267403e8fe6a5d312bc25284b302cd4b9e5be81c1167d4b9625784a50825047608e802ea5c7408c80581eea5c32da468981b718514b7e1e787eaa5bb104c20a80550535413627b92a9062e04a4929904d08960e4a96dc3cd005d4a8e1b3842904a53a4640a92a28fcb16dc2a985510b621a1481584f91d22210a317ce890d0a1c943f2862f10354b6627b88151022059e80c816709694b5e26f84db18514b560288cbea597137496552d3a01e1412968ce5f259f31ac6668d0923120a8e1518ee6a59b389c77d81311cbd4b2e26d8cc4a08b) (ReplayFast.packedGroup 6 0x1ebc1b642658126130c06d8ccd1002348c93088b511c644743ae88af11ce1a2c1898a97153604b411c8265134a17143d78d1d06d60aa43f282a12521099627c823901fa097c1329062a6cb13449aec8492669403e06d92f92642403a9add0cf0026435a9a9c3cb26c931660478c58a69f13ac7f3534b89ca239c9b9836ca66f21341548f3490bf217c04d532b85420c1298ed307065d37ae45e88c110c623ac6f55305850e32e27d7c2d71f5d4c0e95784b4a57f303406d8b92a12716f43c986d9242a1bfc2d5485190a24d12143cfd5050d3ffe8328f0887fb10248d14287a0261e144008fff050e0a2426683fd206621146d59092a01f12f4280890b11624c0a6d5cce517062fe46a384dd097a05bc9824d7b89e60f2c3ff92131d224da242ad00f0a011ae62e986238d22188a1fec317072a0d4a154c79b26b90a1e3c2931d07fa2154266832307b24afc1ae839b1ffe122420e85111b5620c420487ff080e35ec6c386e900820a1c46388cb1fda25e43b386b90ea236bc1bd90a11b1649bc15452cf96de4b3c5ed49878d16261a95fc855263a04b495f531d8f0a4c72968cb6f25a22f6a98ed01307fa3c046c884cd06460f6420484071d0a0d4c767804104ea0c6c3748287119625e43b387511e0640149ae52d18812200474292cf82de348a151cd0918d6333496792d10546040415e8c3108cb073c12f43fd90aa11947ff8eff1b2a0c8c1ec90130f0a3c5427b8ffb07fa0ffc7688e870dd2010414388cb12f21d9c3a887a71e2d4afe1e08849269d450e9ad937718d5423e34584bd130f05bc1214789859a3ba2232c12d10aa11941e08fff1a624cdc191934f108a1e22232c987263a04b44c384651ffe450c42a908f231331ac5b7937f1a11450e18b932b00e601dc1c447a58f4a450c1c4509390aa34c2232c987095213d42778fff08ca423e9ad8ef488cb21540968c6b16de34242328c309fff21547d2c0931a610ae60ea82b8930f21544c393811dea024c99b4f39a1fe41f438f81ba9dff4cdc698498790aa3bd4279898701264d6a4c3cc6b199a342477f82a290ab133442a83a908f6261c28a4cc59f723edc3d58fb4930f11ec1d484cd095212ac84980c490ab320c8b8898709d20c5c1cb8cc50ee21e043ae8fa510aa11bc0068ffb067e0f3c79c90a1211e425a79cd171130e13a418b83971ffe11f4096838b1e7201f49c292bf1bf13316266934a930f261c6414b498a26462a4c3d171130e144c9a74987a2e211bc23e9397198a45c49b78d91272e11bc23e84cd130e4e6c5a48821067e01249a99370998b462415e808104ba33129cdd171272e11bc23e898716920a4c0238354930f37e44c3808f16b12d268b8846f08fa04b44d180bb20462d229b7d39726dd4e66204824e867f13341fa833ea3cf05bc8f35397a2e213342859032a6e313341499370a72b13ac28c53939a8e05bc5fc5377a6ee345a9c8c841107e1e6c748535d8f42484a232c08f036a1194753935d1bf54e3e86a825e81db03b43ad86d8a71b1e9c1c953879de6109478d532b899a4e14995535f8b6a18f2995d23f01754ae61e5844c998b345c5c192c7189e06d472c4c0180ea4ae219fc33f09692d266008b49198a2d649af8c1896932d240398e5f265604041518c28980301d403d93869693261c5a48c6526be30029c3d387130e4cac72f49878546261c5b4538ba04601ec7f353899dce397c1b28f02a70f31644c38b58a70b011c05d5383a1aa097295bc5510b6d3bfe15082bf256e1c7416d8efea703133428a8d30a6ff023c2328dfaa6fb14b4342537ba6f60b541678ecca6f737dc1648df4a6f33d047a187ab1e7d4dde2328b82a6bb133403a80bb05264d729bac4cd0526066420847118e2235d272ac07d010239529b9c78710814dc60238350a6df133428d536d908a14629b5c38f07121c8c728c0772285382e7288e0b025e39ea9b4c2b7089d0ad60f082b4a6cf0f1420c50f3a1e6268a9b2c1e508a14d8e0d690228c9f34f43278d46a6c313cc40b934ca6bf06d4752535d809210429add35b08d6118c632535b96d211845a4535596622e849aa808f1bf54bae27c92eaa6b3141428184bd26ab2cc42318bd2a6a712bc20c497fa0fa3f9c3c380fd06d91f2640b88428f131ea477a8f1b0f9e1f443e48f151e263c5c36e87050ea21e244bf89770ec54d363ca8842a66f2e0c2358c82a6670e4c16e838ea65f06b412b532792121412990c84526694c5625e84bb175d4c3e25483cd26314c16281890b11621d923b4d1ad04811d965fc8d470d16090a358c7690d621d92981d32f1a8d4bee4229032a5db065c20b5289899a4a2420852a38a0612ec65c52859062484c18f875aa4bb1e6c3ad40939ff2024a8f2d26d21db37648f24fe38aa21682669cfdd02020cce951867d04b1024e199903d17f2024c1e58473066613447f192772302334c42284bd1972313c6a3932124c13f8e277823903a2436425a838304bd334e422851119a612f45fc4cd38472313c6a586911fc232de3d3932c8667024c65b833308e60f2c93b84d12302334c65c8d4717ee22f4458926117f1334e279823903a241f425a825f0eb24c0a65bc09309a240cc199c473079621148c0833319a632dc5d78bf117264c5425d8ce38d223f8265bc333108a334c86684730796460465b4cd389e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6415983928ad70a1c3f888010c9e21142b5931525ae4d643b2c90b11624e4c3b2464fa07a071a2b5c08f1a61099604787f109a2071c143812d2286099411b91a309124d5c77a93350fa23c4c64187cf10620ffc1c883710f123b42132c7f1011e450c14384d1025a4e742449357231237ec9b892d726aa314c400900e811f1fc41438265205e15ac23d864f0f62211428993a719724afc87980db1906023c59847b189a220b2327c2650ad61fc44008409205e0a1c9c993a51c3515ae132902f038e13a43f884d1050e14541ce924d19724e8c7144265a756099442683fc84cb0a1c9d5847b0fe21344096939d04ca20b428992c11bf10fe6426903c84cb0a1c0e384e927621fc49d5847b1002353c1fc84090ffe1fec096856b0a26208492d82648ad704b4143939d2736071c9d884e909a220bc28d85a90ad6193c9c98e8e8ad70dd43cf84b5003215aa327c64f256e19b42d085a70aa61d12327c74b0ce6193c79f87b11e854ec627483a5227d4eae14393b1038e13442748515073a1fc492693b7112a0f3c25788312346061c1608d9520324eac730812d0efe3c3c0bd81330f3e37ec0119384a76f0b042688d952032071c143812d27363dc486b84af079e20c43bf879f02f54ec60e384e909a21fc428a839d249a365480c8519074a20846a78f152762468c1ff84b506ea4eda9d8c7f1249a353c3fd93b1276f3c5c3fbc7af1e1d1fc69da8fa48d671fdc35987f0a76b11f48b853b3904216c29d8c287025a4e6c0e387ff0f3d3dc69928f70a75f12ec1984d779aee1062825c4f52095225626888951061499e83f87a48037134400d9213082a01542094f71a4ce3dc29d6c5d70d094eae55a8126a73700a400d80faa50b134441887ff0ff61e7c1c582b325094d0615180fb047a12d2147c28f26814cc626893309bcf011c6f35393a7262e0a9bbc7a5009610427f7c7c10dc600dc7f7464f8c9e2e0a879d39b1bf204b45e9939d150d023e09681b5011e3a948798df8a6af450c97ec3c31de94be697c8d30a54b1e9c97e524da6ee320a90bc7a70b79479618e80e901a9424626d84fc9ec706e40da8c469c031b4c365881a9bef14ec3044c778e4e206a62cc31d01a92e8613a827307151e96208936f05351e7e3cf92a483c3175432d853b0c0d076e0f081db005d0b060278051082d0a8e257831d01f6013c8484265a1ae03ec00e831d0f4a485a0e3c287025a099422c82a3079611bc23883b91b2213440e391a3205e102406b8e00838f0a1c132812d054611bc23883b907ee0a1c132812d054611bc23883b909a20f2c6c884f3096a11cc9ce81c701a237e44178831064203ec6298c5917422114424840710021ffc96886cb00263f4c3a282c10d16425c63b42a3850e04b46fb9365077e0a8c81783f7a74a389a151c28704ca04b46fb9365077e3644268845901ae0a8c8d1840907ee3806418875d038e12d426c8dab9a6233948f28cb8854709946fb82a3025a0a1c24482c726ca0efc26883d91c0237e49ab8f631d9e36ac01b88311e0a16a43768ef7249a3bea6d5c28704ca04b46fb9365077e21141518daa9ec704b414790d71ec54d5e26883d9105e20b42d484071dee3bec76780390dde49362bd924d0509380609682871bee4d941df804721ae4d5a6fbc4d104ca0a1c096847b109a13b49d5851a9beb38046fb82cd1be94d5e8299356a7574d141de53a98ef216c27b1ce5f02663bea6d5c8011b564b4262ccc5916b10ff61fe91e881a7034c7b14ba19662023c5d053a79c4e144c71d53a599724e8e06d8bf8a743161c79e539f96de023c635539da70a011c00e80fa98a72d4c0478c52a7372da40478c6485470994143812d012611fc1dc82a2a7031e1c2de50eda1da4e5a986c237261a444a991c82f261b1dbc79c4c01980202f28f8c4cf261909961328237099e47c427c90052032468c90f932320a518362d4860ca63317743424199899e066484852dda00a4c628f8d2dd04ca0a1c0969381205e21241df939b1dea3bfc9ab82c71dea433c039807f00f601f46fc8ef91d4a3b9c8f8856f1df54e6e7fc8264a72f12ec2815381909a4b72946c2a125194dfe37e8412a6e722ac1065305a42219b27b8d36f1ee2104296ec265099e08dc88992dd09f241f480c87551e714b760969305050e4b741df826523d2444c2678237205e071c9b9809323463bd41ff809f25f14dce54d8a97055204b4815536f88221c0420a533789e2113a991c18721a94c7604181eea12716f43c79092856b13c415a529587964a52982c265099e08dc8f484ed2032401499b52dd84ca133c99a48e5841a05948d1489588261bf496e4871838e12d2132c26517f11f9639285b684cb1344132823126de339498284c301b60c4c991931d078a20c43ae833511ca238c43891ef0cf21f9426e8894a6e31de4418536f909a1344132882ca60f4c1c19a536980f607a2991c4c3115e237c1209323065d4c762618413082a09e40b2931c90a313b4428531da63a0902991c16526454a462d885ab00a6435a3f2c3c5079623f42708d0884cb2fe48b88287025a134440087fb0ffe4d941df930501b609946988ef51b22389c67292f91a8e13cc7c2868b038e3f4c422882e84cb036c2618801012633346978d2306261a2c93088af116a239c471911d04ca30c408084e5134a) (ReplayFast.packedGroup 6 0x2da407e81ad071e0e4c8ce82e7044534762718fdd11e623f412c8431062240523f8c5c907ba13bc15884c313de21142b5801b1a3a351423c8dab184a137c281890912161e9c7ee88b123de19d412c825701fa06b43f883929b570f742b589ef108a0ac42e48d1d1a8a11e427784c3189e137c281890912163f744588d6f23de0c4433a825904ae03f40d683931066476a6a2c4ef0986006c6a28c2516c2137c28189091fba46448dc881719f9351606d84c313e6141448588b123de090433a816d167e3f8426f80fd1ade0c449c64d1d8ad634c2655c8172321253e2b987151fe90c5606d84c309b649b448588b1048200d448488f3078e35bc4a78169086209b418a8061013621dc43a885d1fda1af41554a638b8a347250dc37b0b7927ce6988469170527be81e83dc903305b4742456b909a0f74265856b1905193e3ae918a8b9340fc1ee456b89d240721eeccb919ca2fe42b589ef07ba006c42488191a02139408080db098608c418985c91ade1e1c45e890b04b219d433e884123de13cc457864f19a613f468448198626006c6128c31219a35bc485926d268e20621eec12d077e0f745fc47c989e61f221eec12d1b26363c189801b01b6389c9ad8e5f0202309461890cd1956242c936864f07b927be2658a1b13e627bc42684ed1b55286e06d84c3099615ac00d8a1b184a32f40808313109a13b49a58d4511be447250dca1b099621342768a6314c236ae420883f0f421e6c0d54a1b8ad6132c42684ed108220fc3c387a10f3636ac2e484e5143536ae0808a1b942e286c0d5456b8ad632e25b7c779252115ae2b588e99092430a2e4c3131ade3df22b5cbf91ad2339406d8f71025a0efc2e4905301fa23a426e84e118d6342423c8b6f1c4e05b42b548e988b20c4c06d84c31ade223c474890b02720db427e8d2f0f5e36aa6b7c0db116232ac33c91ee8b933dc409683bf0b9221147d2831301b6130c11884f9025a3bd41ee88b11216140c6358d6f1fcd0f7606d84c3046247bc120867907b935be18988af0c9e239c6b780fd21ae0d9c0288047265517262e48fa589ba34c22e4d07d0f0e0c4c06d85c923de19e465588e912ff4c4c1b645c9862613e445788e712fd0f761f183dd0b920cba327c4bf0c9d3e860b6817716ed3dc6265884d047213ac6bdd019264535a600d8d009957130c11888b111c2218c1208c5387be0cba5d7cfdf0565267627987f691c70acc5f84819984a116c61447f7908a4d123f8c4af24e91ec63cc91ec8f134dcc459476587a249d21c2c5d90bae0f5a069c38501a515ae2b58e848c9f22bc45a88fd11c612741ed832e8ad7013c86b436f8dee0a721b5c36f092e0daa22ecbf720ba351a1fbc1d922150d5613c835487df1304345817704850b0626d85008567138c94742a39162090a147c4fd200e0fba143c0d70b5d09961328ce908ce3422132c45d08c233ba0e3c35706a6023e0288e408037071c268808f0796006c11b91a304ca1024418877f0c9e4642132c28709a2006c0e3808f09de0f2c11b84b5063a44cc80c8ff904ca49d4158844f051e0a8c20982910c9d0a8e27783cb0562113c3b29274851f468c0c3921f09a247a41c88ab5035600bc38c807506150996096828709a2006c0e3808f09de0f2c11b8ff9234622541c891711dfe3bd476883c3266a1f441b882b301271e24789401b838e023c27783cb09a20a1c09682a3003611bc23984710786364425a831d0126099441883f701f60d3c027841884cb21141e584d11b2211cc237845910021ffc410840725a23c0476793150a0a242c4588265065a389c9cd92d92321024e268882d128e10249c98e848037071c04784ef07961344143812d0ad6024c00d92750562113c147876508260a44160864e8ecb0f2c26887fb0ffe208440b88151066193c11c8683047607ac7e48d648c9f401496c428f838e023c096828709a20f2c277856b051e0b069d28d6a851f1344416882f0ede071c047801b09de406455a8d7a8037024c09682870546006c1e18eff1de9006e049812d050e071c268808f079613bc2b58fa10a3222544008821003608ec2d98abf2176104200dc3cb112a200426884ef203244cc25a837106e6113c95c9267002e004c00d881921dd024e0968287038e134404783cb09de15ac327901f24ea0a3c04981d503962a6c54b82c1005e35ac992464f825a0a1c0e384d1011e0f2c277856b0c9e3e749d988948c9f0a1c151812d0786024c1608e268ad715ac07d9341047a3dc22b5c051009e1042151d3a909a204b4143937110024cf40e393b10ad6023c1518471273a1024327931508b221143b285048c9f4b3c9cf8df0854715ac0e3808f050e04b49d493b109de0f2c268939b0ef2193c1d0934105460064942464f9dfe36547b8456b838e4ec47d2408f838e40fc04743ff8c4e3bf2132cb53175e261c655408f850e023c132902f07b2071c1ae87f125f24e947148e2709120bc417282ff05fa0b1c7118e251c663fbc6f642c1993e036c5ed4265838e4a9413242b389a20d741ff839110420dc425a8ed11e2a3ba41b983750dd2398478b80690ea21c3c15588d512ee1fdc3b0426584ca023c3f884d1038e0a1c09692f90ad620c43ae877f0ede0acc16082f1096612c46b48418858326740e342b389ee4e6c1518d9505824b2480c90d70f3e)) (q (ReplayFast.packedGroup 6 0x2c8a085cfdd11e623f4129835f085d00b600d810b049606ec2798265025a13dc1e084a1005a120c73c80fd261647a488986f9190639047da90a10e8a1c6441d43a9878e1c420ddc02d09ae00b411b9019108206ec41f424b89da00b42648237203220fc79a81bb8f361e8411b81ba8217042c1d4802d18ca35847fc8f390752042c6328d61005a47a488986f9046e40f40968dab1f0220ec3cd87a118d639e496391e922261be426b8e7d2346092c108821f100a396473d87e10c3618ec6a54e799e724b1c73c4c6ba11231aa7c0cd610df2135c3ef8f63849620126b0d2f900364032632c02d046e13cc41f8841102a1e6c26b8871a03206ea23acc6525c1042e1d4802d0992042a1d4c3a9005a04b4832903d077d0ea601691e92226135c2768519073a0ea426b823708ea468c817815b10e1357e01c8d5e87af11d423d83d698d7407c6b086d8825704ac9b44c659ec64b9a62dc02507a23e02132c26518ca316c22d8c6a9e7300b4789c4f9046e135c80c930c9e17121478d4445888a3c2a720c2c7059a0b4c7b58e090096390414e86fd105500b64f7802c8257009400f812a9acb40148524d619aca00a4095402d9ac204b401682c70786006c6808f131d9e3e8c8a588289e2709ec65c4d7b847235ea6b0c4ed0996146c096802d058e3582785c15f1ad31f9c1eb4d61a07a0ef208ed1a3030204749054d2f846208cc5c94a9781fa482a0c6c18d152d1d960e587649a4711ec8aa4cd389a64c5a666c4671a611fc60b687f0988343042d94bf7a32e14625f5c0d7205d27ce4f98d00956b12e41f84a9b92124e5a54bc0f50491047690f811c926b0d2c1df4465a1aa119401747258e4a4292388c313097e218a33dc77d253513fe22f83f088bb468c90f81a688630e741d488708663139c23a8518862b238443183e106610a3611b90192036402c96e402d805a320a02dc46925a63f62016c05b1fde0c545f584ff003624d46d583951a621e9c27b8317208a2e8481080fd05424644422801b08ba4b5c280890911e600b426a8807051a33a46c8918d08610a3640388450036117496b8501121622c433d8bd318520fbc388828d1a1d24d63d386d48e23338c689467b878e136c1609223086113fe18a805b062e0e54825445d897212f45e343dd88b64af2016c01b1b2200b21c2c1c11d4900b6016828f89aa12d202dcc83062a135402d413b8dfe201202dcbf90036340480a828f219a12f402d8d9102762114281890912163f7445883ef08b90a3e6b4813b108a405414792cb097a08c402d801b0a06242c45883ef1a8e08e49658503121213e41c284b50622345c1e38d9311f90a3e1ee8314827740cc18a405b97f2006c68083151fde016c09d8d31097a433400d90331b56211427f890b116224247ee90130fda1e141f7867b1a1e310466b828f19a6040413c831104b20d6433a89348cf7016c9638fef00b604ec18a90331a6212f4866801b1b56211427f89091fba242c45883ef025a345c6278ab515622fdc22e8253051a1c446c5842d1b6d0a3680987851066204c9499074827735a42608fef00b60c541d69033108a0a3462789f30276433428192c71212242c7ee88b104a62fdc1f781ad102e442c6a3413b93e6313c22c90130fda3334697810109ca2a5c69183ef02ee1a2c45788b511663f74448893b04a6096409d867a952f2a5c54d900e851b0c548098785206613cc1918fa108f2365480c900521123ce414686ff0de63b4478585b31e26358419d80f701d616041e8802f014637ea7d0cce5062a40cc422805b202a141448588b107de130480e8c411f4204047f086750485407618a9033108a016c80a901309821ff43fc901ca17704046ba501f804e0084095501da5e62ad455888170ad5403e80987850ffa1fe479cd00f0ad713cc7be879b1085016e5fc801b1a020c5480a83dd2596130481988450a06242c45883ef1a8e0c547f783dd003608e480290130ad613e402d90228ad7006c27c938b0472404c6d5848525c61a1482e856b1f423a1a531c7710f023a423f1c4f90472406479c882e87bb13e490890230472406480983dd20c504ee04480b914c604ea02dc2392032073c0e487e3096a0cec18c833921920654056854300b540567f78d30a01f20cc9498e909feb22940e24fef862a3e96263884d206510ce22f84329e731dc479c4385870a1a127bec6d91d221e844214f71902e442a3f4c7e90bba0f5a6d5cd31189b313468b47eb87a6113a36ac395056213bc81045df8bbe1faa016c6d5005a0f5a6b7c4b12195351626a92fa9a3b15442d24beb862a27be26a9032851f0f1c22d828e8fe305c45f545fd88d221547ec45c984e209cc18343dd84721a1480290130f0a17642fc83dd0b6515ae2fe81a487bb03dc07581db27050c5665c8bf9190627bc422856b07ba006c3f885c9109234c496b92a31212242c4878fdd1122351462684f723221e9c4038314989b116c680431581b6130c458824102ca47bc33c867524c23f74118801b062a309467c82b320ee095c68e8cfd16c206b4214905d0cba362c6c882e704490c5645891ef0cf219d406d84c3048223cc118835d078e35bc0b684311a3a0c441508c4d072603f409c81370b8a0c526a2c0db098622c4120816523de19d496b84f7003633a46148d6f02da1e9c7f082570622) (ReplayFast.packedGroup 6 0x1db48d152c78b8e4b1a9f8c78526614f9e2e386a48e7b1cf44ac53c7862e0e641c753c5897211a42804d5f85aa357a8ffc0fd2711456632491fea0733bc47ab83651ccd261e2618986a00b4f147724109821212d27dac10113493ebe8ac8fb505923eba5fbce351dbe0cb47a840c597ee031241ec4ed107914564268f34874b13a41d285148a2f13a428b4fb59f5a0b347da452ba78e177a294c84d2071008e01185290b5a14ac80293e70b714fbe07e85b8a7db137c9cb53eba3d2180c8d153e989ba140a9efd01104b1008e9ef8022a7cf05046c853e5897a140a9f1c11720a54f6e34493daa7c34b9c7ef922ca6ab19dc31150ab8d1212f447d4029a6aa0fba011c52b004600a485585b6a05340a4280534790924d1a9efc23920094f7634489a4a7b71a7c4a185dea7b322ec34f534b89ca4d2a9ebc16d04191f3e8f487cf10614f5626b9334a7a713543bd882a9ffb13547fe45f387de22e42f953d181e24a9a125c84d04954f3e078824ea40f13e490353cd8166088a9e5c0b50b454f262688414a78f250c35253c59c0e0b2c7794f459e8a3c441f28ed885f70bec14e52398e0a48e296ec68f09c64b7229cc5ed0a711b6e36d8579036546ee21c91baa78701dc8be53c180be04cc2c38098a77701849dd53bf8f6e31ca9dec6e30e614eee01b81fd05aa026a9d8c80120913aae37393b08c2f185c755861b1e5d185e30c86171d65427e0a9909ea773158c48cc9192501260e2cd86f513054e560228536a21b08840605085a72a40d44b686148ae301d42b84d7385a6018c6b95025a21a409484253b780d604c421d53b380d6467a9d8c03f0a6900064b6896b206a426400053ab840227129d3c41d0c2237029d2c065006a080c04d4eb980aa3ae2863c2cf218d1d8e3a887ab0ec548be8b3922f22054e8e03081fd1ec1423601c908ca73f45bc04d539d8dc2160489d41b183622172749ce932335472e8e590be8e4b14ac392518fa31e44ea920c05924814e6e019813501313d862c08f60a4731b7491c53958dca179c29853938dc2159c86e454d87f63e0a000c5630dce15340008534a6d31bdc17a8347053145963d78751065a1d8a883c513220d35ce3858d729d9b37d416c82d31d99042e26f84b9078e13f408589089b3f1374281849106d923ee26f868f20e5023e203808e91f30b246cf47f380ea01248b2446d884611b447c87f31fda25a23f9c8fb11f226347f693688d771aec3f95083a10644b296ac2f525a9495e01b9256a5ab0d1496a50bf8e2a42fa9b9c41d1ca14da63f986bb1c8d4d667688ee9059637ea9abd2f71f9d4d564a1869ea6973f6489a91b8a0930f2c2399048a6831a2456b5339847221c483e90ff0efe1dbc3d08d64a6571de44248828a64f08e482e47d389ee20f239dc73b0fa54c963d085b68eb71dbc3ad53238efe1ff44185317909a41e294cc4c10485488603e9230a04f065c99c4de385b2378a7fbc2371fed1d9623c87649bcf05146f34f7b89924e526bec31f253131660208d7c85db1bcc17645df89824882090c12118b10f561ea85de9daf00dc76b4e4b85a63dea476c8ed1c953dfe1698f7e91a701c446945338a4214ca5d0cba1204d451625f9144821b01ec08650a38a42428a6b1c6cd1ac54bee25e92faa5c3137c86b82589c2f18ac9704e0f9c1e15e470b530d96aa192465a530b89860912926c5ab0a52493297fd0d71f994bee42a82449b13060c6c452f38b1619aa7f0c1011fc14b9e26f91b8a137137c84d519982024662970c0830abd4b7673186a2a5b71de499840ed8db20c6c07652d98986090a968d03f07714b3e2688830a58f1a948148504a52309c494852a7899e4a9a8fbd1f71631062e2ec818aa52b08e494a52c19d7a4a2295fd2ff0a0d4aee06b92a3897a0912948c27506a54a3e9018b8aa50b01947214d898bba362293ad22723ee2c52933cfdf272d498625e84bb1765496e33690f31df9493626892131061488e1e683cf26f948262548418a29709c48a551f78ca22b2a077c0ef005d47b61e5919d89e611320c5c3cd03153e5637e8f949b130f346c4519789be140a401c8030825024e0498ed0a31b42cc91b518997ea0acc5ea514b84e60c12805cc352016300a6fec4f310221faa6f7cdef229637f4717515583820cda6fec12f1bf9452e09881331bd9450e03c804b017d398e45d82569bdf398c70c81351bdd0cde347833704ad44ce1e5809ea23b01b46b8510b8326060c86a50f39e3e2dfc3218b7aa1df12bc25284189f433e8469650d79fba4c9a865c1830326049a69ac64d0ca234d2852c2c91d9d41967ee9076a097133c11b901925b612d2822d227163940ce3498654a0432d043268c44a03b312c3218c44849b03c4126501ba72e304280ac68f09be403e35188bb04b14036693864b1a41402e2308c2a9fdf2dc43268d269fc313949194fa38e1e23627d0c6431a4d3e065708f398d1e137c8fb4ae388d6118c5714f1f8c9219346a14e7d8d1a410273dc68d0c3d39e63248d2c9c83007495d4d7b87de44d41594d6182324822635c01f002606a2085c4e50466042a632c0f30b6123ce27c8d7a90e33c7c414882f20ea12843d088408c9f13c488b442f8232414a125c4cb09da092c79a879b0f4220fc6418871001b193c0064265a0ea20b2125c1bb076613b481c41bb805a))) (q (q (ReplayFast.packedGroup 6 0x388c16386c9003200ac36b81a11c36010404f827f07d6024471b89c1100a05dc71382ff05fa38cc6f6870b00c6469446a88db206a21f49ce86571c5617fc718427f84e638941388e23058e389c17f82fd1c6637b4371870b00c64a7a048c2731c4a09c471182c704fe0fac0b681711c6e27b471382ff05fa38cc6f6870b00c6081404891a51c6223542ff8d531c55027e51e89c702da2772049d45f025a09cc00c802104e2009c04f8a25012611641dc80fb1c46389487582cb25a237b44ff884f01750ee6096945f013e024c22c8a25003209d40108027083a0f7c30c92d1077227fc277884f2096292a049ca2504e600640108271004e143c07d8a2701264d6477a83df126246a42d54a278032009c07d8a2504e60084138937b07be4e145218ff908ce28f204fca35013e517c0968019004e143c07d8237145651845134a2ba14a3bd2513c273004209dc13883b9078613bc869844f144e3b449bd8f751db624c43e685aa944f0f0c00c802701f609cc010827104f6289c9bd81af1ff229e2513c273003209d40108271004e024c9ac904b0fa206bc10b8f0f0d5a3c6c788869d14e5143e13982711c4638941648e28813f517c096827300320084138809f1c46389451a82cd059638cc6f68951126238b471593b91c5d027e0968019004e03ec26b812d0032009c07d83df046e1b4436486d704ee107404f86190a1e0ee204fc237013e1b4436486d704ee289c287c4ef02cd0f7e11b9460813f517c096801904ea09dc013835d0a1e03ec11b809f09ce132425a409f825a0064013945f06ba143c07d82370626116413a8277083a0ee430c8d8f1b2628b425d84dd24da242447e809f04e23b3c12384cf1d0a0f7c515450f9ad6389c28783b8a8d3040453354679e0251961968ecea8c713bc1df546189ce132480c450f89ce143c80c4a4b858e122a427c12d04e609d42398477147a0ee41e18a4309de137c25c84fd12123f743cc839301fa0964347903d109e292a968c4f104720b1c09690190a1e4b42875c12d083a3bd430cc2731dce09c47678273212e0b1c00c8021059637e44d190eb017e02ec4a889311d4a3bf42b0821b1df23bdc03686191d0a1bbc85150a584e609c48528ee6a8bf035c817945e93b7289406d89daa8bf27e406d8a5088670f1c219451f8ed6147aa2ec4a1105d227e748889ea8b7204c41d4e1d90023872a2cc2b120d1515e1c790b9071151562a885b89d933b2412b5453879611cc20a54518f0a4a6aa27c31f0eb55136323944b8b861a92a24c1b70c920cdaa23c11904bd3f6e274839d1fb5511632486a0a8871d5441f54419fce4e2c823543f8d1a507aa1ec813101e1b62a1dc649249550e63479198a3f3036c983920c8bf34c8c11c86850bae16f42dc9439284617e4418419b89ae066c8fc54398b7a16e4a1185aaa86f13ac14653f78aa218e29e3c317278e0e641c4901727ee0d42a1acfdd1f9917ce34581770be550ce3d0879b0db150c62bd90b2887b10f495a542f805a26d292fd25f0b7150b605780a5005d159e38486e10ace1cb28e0c03f0a6d3dd616382d123813d86370806305a63dd47b04dc5807215ec0318dc4a857033c02780229d7f15fc75f542980e604fc8b452d3a5a647ba3aac71f105e1d540d5542789163bd29cac16d08d24b4c1204d53808240d482c8d532729509637785e9272950260fb9408a8471d5439086d8a8433cec73381331c09507e34386a0a83b14fc07a85aca837035c3ae85b0a833072c0ea80ee9cc71a3c731869ea82f211c19b54158f3616f2a09c72306f646ec15f4f89a266206a011c0231f114ce60119338a57f008c95f40ed804603b2885c0232215432e01190caa097008c825426580460992438c02310e1298e0118a6283b7008c0ed4465804611928e7c023239d3df60118f7c8ad7008c2b5538f80464e3a08ec02302391e7e011879e8553008c15450938046424a93dc02324f54e0e0119382a61f008c987539180464e42093c023024d435601190d482cf008c0b352e980464ba2748c0231d21411e01190469743008c5d050b9804642e293ec02324f9358e0118d6283c7008c0f141958046065290ac0232429484e011921281c7008c07140e580460392086c0230219432601190c8a0eb008c83a41ab804606aa36cc0230db100be011802ea0a315ec9404ec180c207f404a49558e16018c37182d5006e41448d28ec10136117c4aa8f689d831b8c76050518e161b8c16a9050a3531f348d4541180c63dfc92b4dcb80f2163c6e5855e8d771b7c35d91a6a15f04cc857466f842618ac2c586010cdd2c5e02a8b16a81f020412d8447209d2b2616e8ac885f7012c17d526ba4d63dcaa06c06f1a6d502e03b82e722fd0cf619e84510579502601b80610135501e0ac820f00921f0aa02c7b30db50b0622d82c0a8070e541cc80be929f08244a742ef80ee0bbc8bf50b397fa42cc9cd540185ce393a92bc06324ad49561bc9254a7ff051489053fd8e22242a886c2eb22194bde26f84bd0d124bdc12253fb88d24f8282bc5b120ae16b21a9c5c720e50a2e011835706a6033c14553f99b2212d2208c4af094a10428bac0c922e903be01180e701dd317e62f846918dd04ee2d4813b10614fde01186fd2171491601c9245013143c600b90f0a7eb008c6fe879ea7e70fbc5bb476d9272) (ReplayFast.packedGroup 6 0x137427a83a906920e5c1ce812d109e12dc4eb868904ea09c44da88b701ae276e6fa89fe896f04b480f827504ee1a3c08093511aea397c73484b7096a38ac1df484f93be29947168a008753213c507839713d213d41ce89f7108e277c26e812d096e13542688503077e02444ee89e11216363c6c983a91359213e27a812d072e0e7400c8027141e13541df80fb1c4e036c52685c71df513d61a48ab0898f09cc13a84f4873b04b49d4884908190e5e4288ecd109e0e5c4f6839d025a006401380fb099613a480c86d10d9209cc1388d871ad6276c3a2926e872f13a41cb84c6909f13b442749fd93de2932427c84d109d0d966c58d7506ca36ba427c4cb203204b4427901f00320084206800d0a3614646bf8d5705fa28a485d89fc9d2f12f49ab4e5ba226103272cca57142e2822718c4bb26a114de29b8a1c8f9f135c3e74a4b84ee09c48b643498692135c718834907d613dc7768e9713a600ac74b802106920fac27981e91db6354c4259113025a407c52584fb09ae2a2c5108a67036a040472d8e59090a24d49cc4a4b94960d22776ce3306913a5e1a484d71d2e292a76dca9f06923b3627683ea9d2f1b2436b8ff91ec5199606d89ef1485197e2689264869327e433286ab10ae197c13a827106923a5c6fac4d51be93a5e01580190342024424281371c523a1c06d809e8693134400c802b04ee09c42d886a90b5a20841a484189cc312f49ca46658cbe1aa436480190cca19a42a385ac9cbb29fc2708a569c6f1214743484f8472213a32fc12d0032009c07d87852026247c3648019004200ac36b86a90b5617fc2a3865f0b1614b492f86849c6713e41f54e3190a64cd2717c0fd1fd538ae70d88371c5538b62e390aa9c57008401384f724e1285ea1c8101202126d625e85031212242c7ee88b1048a19d43448a1714c246644da4e1b894209d41388e1b01e60d6210cc219091138967a88f370f6e3d2a711c27304e23bbc76f82cd1e95386e1a58e1b106e1b4425686c90b76051c6e585ac9c3f0854110863a9c3712840a08e0984ea09c46fac78506b113d627b84f49bdb4d7c9544d5393a6118c54545f38ba617ca543c47128b129ae1188909121623f44588325261528fe9c38f5e935b006401380fb13ca26b45438a3e822f136c26e8a5b022e295252fc68f20ed283e11c8a0e90ab12f442a908e94b7137c26d8a0489eb1e5c1c5411784e609d427a81169497212c8f44a3d81b60902513c64d283d0c263a18308941f13e480c49cb908e2ada09bc13714d629fc23489ca93db13b44e445f78bee1a124e4c27504ee132c9fc49c7858e0e2636886c90e89045e08b8388938315e449449b99c120b2c7d644c784ea09dc26393f8923f1e1426a9290909f13ac26590188e8309cc010802b04ee07ac99b81ee8d4f3b346fa8eed05963b6a2fec0b3229514de4dc810114c9115626d84dd14a9103600c802713de03ea1efcf470c3a3aba1dcc4c10bf904de09b845f08b6273209bc9c908c629b2049c68914e5024613b827101220ee43f6809309a2104a049ca7907be0ee43f680910126517c0968019005609c401383d9026e02e420680fb0a6e1a9c3a084a108aa069c29d8faa8e8309cc13b844f089a18cc91d46a784e6006401582770cb6069c22a84a1089e18b42264537825a09c4a2f8091077210341ef8027003203ec8d18027003203ec11b82470a6e3e6431ac4f1203114de13982772339103671183e51c5104de1ef83b90fda024409682730032008413b8271017a436429b8e4d03b23d14353812d00420244139827707be006405e90d90c6a03f41dc85371c9a0764206827309de0f7c044809328be09d43d3903d071621141ce81371122294454f890f27d918d6048827704e60ee41ef812d0032008405e90d90a6e39340ec840d09de09d49c6440d84e21fb47a2812d203e103431a81010d4f283c50a86470d52285a31aca5b14be191c3548a608a6f0244139827707be04b400c8021017a43641dc827121a6407c20694691441103673083e51cb90f7e0488093025a09cc13b83df089a434c27384f1203e10321efc271012609cc048830b07720b1ca2f8021083a0f7c7118e251c5237b437683e5006e0a1446388cf1fda21f489690c71c5a38e483886351c62158491b43df825a024c048827104e60c2c1828019004e03ec29b8741046e135c1ef9463203114de138827306160c1409686d10d9209dc3a183a10f8e14dc22784f1203e16f229bc6350b6d0ee627983b888ab0064013850701f510360968273003209c4013830506160efc3e687d11bde444c07d43b98772024404982c728be04b43648273003209d436b827704e2009c20e844f089a0fac07d8e231c4a35ac7148f850bc6103430185ff1c3638ac70f86ef1ab6231c4678fed123e44b429b8e2d0ac218d2206d45f025a006401383b907d603ec6b582750dae1b2420e8093012209dc139844f089a12d47c28e291c4a09c471182c71c62103470d83e3040e274c0ec86a7045a11548418e2c881b178c206860521c238ac10780450dde37b42bf918d2275143e1f185e1040e3a5a1f5c23704ea09dc26b84b487733c140968019004e517c71b80fb07be36cc26b901926e2518a13fc3e314f102460968019004e1074a2f809308e211e404880fb046e135c2799018812340bc1398e2504e2)) (q (ReplayFast.packedGroup 6 0x1a245d284d7049a2b9a1d5c4e7227d03fe07f83490d321a6c42286890d0e0eac5d284d7266a31e49f58f32875721144f78699025a1a2434387a9108e0f0c6348b9927d63bf207fc0ff025a1a241a4848f07561ea42e3860317322e7c8ac92e68c073f541e18efa8757123c07f83490d0e0eac63d8fd51f4e180c6368c7f18aa317425d93fa8c073e9c8d184d703ea4dc42458c5f0c063c443248c80891f1a2434386970d522e742478ba28d5308dc82e840d18f11a5e34486870b8e1a5c11b905d18f51a5e5ce8da320b90d261a4849d899613b433d448fa43a1a2482e92051736170c6d140ff893a03fc640848f075519ee42694430a29123e2478669846e41722e4c4d720261e1407c8cd31ece4a1a24ec68718f621143448ba5169a135c93f933518de211c64240ff8d0e03fc63d448f8d0e31ea07fcb4d01fe1de41d5842b9092444a1d5c689174903fe34480ff24fe2e9207fc68901fe2e940dec19119a503fe096868907862e9426b819b03224c8c124829b01ae03fc34b85c30b8e0eac639853b0cce16ac4108fc081ff03fc0de41bfa3221e9ca278e90837b31bc9f68c5681ff242448789111fba224448386a5146628dc63786471f9a04e409e81bf037a03fc76b885e8757170c2e38ba3169640dc639437d862e19ea1afd0290d410cd626a87851fd10ca627b84b484cf20fc41d878702ab12841a4800d076607a42e48155106e0dfc41c84f31ebe099c1948f4f066a381c1af89ef07750d7e006827305fa28fc545433584e23b943718063006e4e843838098865300347af871304e23b941cb842f073a0ecc139838907560c0417f91ab1c0e28fc78d8063006e2a2453f89e5150a469450284f50d12236c85590e310fa170491b4267801a09c477286d10d920b1c16687451e9d05560aa82c70712388a0aac39703d200347ac8e1b06fa380c0a28e350286399406482711dbe00f42e480690cd20cd46d88dad06921364250826704ee0d7c24788211eaa1244194842b0a0623f448586a90fb60f8445888cb119a233c442898f01be1fd4345824302ca055420c89a710c9124601e849c891f09c45fb8a4d144a0c04712437d801a3d641388edf072e07a42e4834909421b441be84910856035c817839703d200342e482711dbe3d6470d837d05960d7c19a8db11b5a1364247437d84e23b7c01b81e9001a17241658f590cd20e5c1a48e65028238d4065839703d239940a0902f06fa0cd4473800d1eb2386c6d88dad076613641b68a57091f123c27a88fc81970c94065849da1164252247c2711dbe00dc0f4800d0b920b2c7ac8669066a239c1cb8e1b09b2128424e848f0a06243c43787bf1cca0db41be814114ca28e471a832d0d521ef44638fed0f811efe1388edf001a3d641cb83490da21efc248ce351e6e00dc1658669092237144188f511e4620d47a58e250b0e4f048c99250906b3adc89e856122723cb23dfc0fd011247841cb46698dd21bb43348f5086bf0c941af8a25073e28e2354c283050a3d441f0866990423d52248c1450b52380c79182cb1b890cd61cb800d1eb2386c1388edf0b920ecc1a484d909421b4445788df1212261424886690a062a7452183350eba1d7c1968bf7028a093479b8e251c0627a441882cb1b8a4c2c75b8f230d1614ec54843359b6236b41388edf1eb20d247a887bd066a1efc41082cd01ae00f47aa8a2d0d523c5c17e8e03028e018c2c380fd1efe0262354c27704e211641f2841314d919a61d983970cd2290c261824d13d119a61cb824d09e912464c289090922140c54e8a4306260c9c52b87bd073e0b3451645c984e63bcc41b8eee89eb12ec25e89dc88570ecc54f430986121aa20f4c4f903d10d863778dc483d30ecc0f48a9e86131b44364827304e202cc334830883d314dc00681e904e63b9c27b84f3106a212c5008a551e0e2984212842d25fd07a61398ee70a6e13d426c800d072e13cc41a884b106e3c1c8ff8f0306c228d46c78d9304e63b9c010802b07ba116428289090b922814215842d11fa3a9425c81e908fe280a2e4c50512123f7497082530d1e10b45424537801a3c2227ac27104e60b1c1c49096876721341d943dd8da21b242e4914b016e1d0a1d9c4cb001a09d413b84ed1b7a12d2006c3dd108a0e5c13a8277153e132c27684b50a3600341d98a3487bb2adc42391d515610ea626f83dd05650e761268397937a0d261ce83eb09f204b41cb839d205e0ea44228e5b07d613dc9ea8935203e0d24a178efb1cbe171c29b43a9872e2a7c1d484f48ccb116c1e38ab487530ea41ce840d89ae4d721d4c39d1faa10341ce902f01ae0fac1d489ff149a171c50b84f714710ea61ce83eb072e04b43328f0907520df41bf85bc8ccb0e741f584d9272e24247ee84f7012210341ce83eb072e04b4139901f077e20dc41a8ee727123c1c5108a55085a3f32206ce3307390ea67848fff077d0e761d4903f07524acc4fc840d075213d41ce8689097a199497b8245143a22c42e3890b12b2140c3518a5b0d1a32ac50a4665881a13d413a827101ae036c4ed84b7897a137c34790ab0a0604c4977440d872e2a7a1d4c4f5072e0e741d4840d14ae27a45048a9d0d121a3ca1c85c71fba39644ab90430cc9103609683a9203e13d41ce84b7108a211c206853713ee386406d89fc896f0ea427a839d109e) (q (ReplayFast.packedGroup 6 0x21c759808301023cbc77885732842449a043ce8d1e8e081401a828d1cce017c04481ad044a021c16382ff05d23c6477881c328420252043c0891e8e1b9477187ad1de2021c165858d173e2d123d6ce6700be02240428f2f0c2e50842b991728dcb004c517428d9d1a0a3403d807300fe01f47598e051e5e3bc40fb8153006a23fc7718f070dca3d1c5268573143642b485f46e580260bd41b783d9197e0c8c8b08f530b2e446c8f58ecb143a3d6c7af85e31eae1b943d6817d22a625e444d428d851a3b8c02c8f0705ea28be8b092d50b61286e96a8e3900c6258604b81351e7523662c6910120ba3b2a146ce8d051a3bc431ad06d1e0d0a36783832b1c0a0b2c4b08f2f0b1a44042da86111eae3cec387828d028238e450d8f531d3a0bfc78c863511b216145488eb292c3010479d89318e2a3c1c1958e0505960a342b78f7691ff3c1c1958e05059600dc37a801300f601fc7598f2f1baa3d1c2cb912b2236151c7468f5b0bc607dc0a98ec2851b3c1c1938f4d06563814165828d05fe3c6447f85610ade16147978f47220216d4895862b0c223d5c7468fa31d6523fe1938f4d1e0e0cac702828d05fe3c6428482cb006e018c04d887710ea416475a8f5b11fe3a3475e858d11ed23fe1938f4d1e0e0a3417f8f190656381401b80630596142404d887510ee41641f182850dd23d4c3e6913d11ef284479746359e0e0cac70280370596018c284809b10ea42647f68db70c2242fc79785b51eae1c3c7238eb30c621a12284c20904063d1c8958e8c851b3c1c1938f4d06563814165803700c6142447b858d0b2e3cbc7a38dd51d6623fc746805702b218d430891cb217e153c20e892d03ea413c43f825b273618dc71c85d512c20a340d146359e0e0c9c7a6832b1c0a0b2c01b88f70b1a3cbc2cb8f471baa3acc28488ff1d1a05640318db7126221d49cd809b1c7207d4521896121a218d40f749319e0e0c9c7a6832b1c0a23dc2c68f2f0a12284247fcf07064e3d341958e0505963d1c0318e9291ef0c9c7a68f070656381416585090dea36dc5728a2f026a38e402980cf0a8e00bc356c5d90d09142637a856f0b0a3cbc7398f46865701cc0a1830112610c9e78386ad1c72014c0a085a91ea61edc1938e0500e60cac2b08583017e3d1c17e90a91c9a50a46348f18865701cc783814100a60b3438586e30e6225b44b590591fda2844797858f017e02f417e8f190bc2391c62e43278d5a38e478381410b523d4c3db82cd0e161b8c07e8db51b6e36e403180370b0e25549288d731e3225b44b5897306ba41647f6887d01160a148d2809b06560c9c1e384e111fe218c72588f7121635e421984fd1e5e06b40ff81b900fe09847a385090b163b1468d46ad81fa36d46dc86ad1c0a018c2c3813518b73774a0846ad859a1c2c3718f0700e6050c0268c5b1e5e01c469b856d1eae0e0463685991e8e1ab44c58f1911f225c47598e8d02b2234a356cf47059a3cbc03886e31a6e3d5c2b68f070172317c78c8215111a18f430b8f5f0d5a1a7463e4c6d809a3c1c05f80bd05fa3c6462f8f47215239348b48c699eb63acc4cd8e8c98bf0b3438588f912e2317262dc04d1e0e050c03982cd0e161b8c6db85b50b1e3d5c05f80bd14360bf47a98f190df6316c7a3858312e2447462ece8d041e3aca62dd0b50d0931562da8e6697ef38e45d1c5a91ea52e7e2c28f3a973715ec79d4b999e4a2d362b18f3a969715b479d4ab58e2a01c4a0388d5124a46949d390be953b40d49404a918c563d1a544c7050f660b1c2bc91df12da40d437089c1250200e47718e050f170bcc783476385b63812000cfa91eae1c1478c82d71dc637947a987ab0ec616642c98f251e5e3cec00085668ec70b5c7718de51ea615847d48f5705ce167c55f8dd3064625b44bb87628b3f3d1c3958f250f16167a4bec077009639ba0fdc709058e0b341688ee31e32012c6f282f713463d4c7ad8eb30bce172c4e2892503f640d47468eab080a38e41a289a08f17158479d878b1de21c2c16682d11dc63c646f282f71ea642147ad478b80f21b841638fa91cd63d5c1ae87b30e0a1b6c3968e3912da25ac0d7903512fa24543c58e8d0ea2086c7a98f19069e2a1616b8ee294cb3a34a03896c94c34a04783891b20da24cca1085cc94b742cc6af8e3914ab50ac7464a4d80f601fc30b4a43840a07fc746942b1d6528fe26b883094731bcc3788828946700e48c74a2d807215fc7bc4a29802e004c0f74a2582a6109c0fc81c49443012c7274a1d8e2e1bdc17a918494371ba414192c322c928562ef89432875283e27784a307a20f4c07293c6940b12f482049ff897a24244858fdd11623f340fd824293fb0b6c7b2486580da21924fbc65d1c39279625c93fa8a73010c29c49e185b64e8a3b1c6dd0ec5277e0ec8f7093bb1354704451f9092147a2b8c0490ae10bbe2ce82ee93b713449d849bd85d64f0a4dac56d2765269e25592e885f71bdc17d47738ee64a4a18ac4bf062926162708dea926b4e2c97148ed922223b2299c0430a65237e11d8c5a90cb0b446b8484f89ba43b2425c4cf257d03b693d80ec907312c4911483586f2286a3f1c4f31ef91efe16a8d5c8e0f13543f146a984ee4c3a34dc4f327211a6636b8d628d2f41742dc823d0476156c077802f0c07150c2d6448f9d12513ca1e40ff81fe) (ReplayFast.packedGroup 6 0xa3412d8f191e0e021c7a68e8d0e5a3d6c4fe899b1c0a3bc47d48f571a6e3cea396c5f700823cbc12d8f19017e021c7a68e8d215217fc7028ecb0aea4e944648ee28bef0104797825b1e3202fc0438f4d1d1a15842cc8e0505b60194396450f84b63c640438f4d051a17dc542850e851b02fc0438f4d0dc61b7c771828d1eb5143e0208f2f04b63c6405f80871e9a3a342fb8ee30bc2233c43e850f1eb642a470285752749143e12d8f19010e3d3474685f71dc6178482c896d00823cbc2878b4b234d17de0208f2f04b63c6405f8f07010e3d3474689fd1c0a0bcc8db4041817e36dc2c580411dc617dc7654041817e162c287825b1e323c1c0438f4d1d1a010437185e105ae41644b688a11c0a42a47ad872f12023acc4cd81f91de23e3439482e726e5240670b87211499228612d8f19010e3d344508ef114362552450c25b1e323a340438f4d0bc2233c43e80bf1daa3acc0e193ba8a1f096c78c80bf1e0e021c7a68e8d1b6e1c2438587051e5e3bc47ab858b15923b548818fa906f63b8c75986111c0a40ec2f0806103ee054c20e8d5484b73c1c0438f4d04b60f8e38489cf1e5d096e05f8f07010e3d347468db704b63bc417288a11c0a143c01a8ee300b21c0c7368ac91cde283414d8f2f00fa020471c83390aea399c7599413025e07dc1f1450f817e096c7788f0705ca228470280871e9a1b8c16c890122523d5c4b3850f0b163cbc79d80651a6d259e0438f4d017e3c1c17288a10b2d143e783825b1de20b9405f88a11c0a24048948f57010e3d3416c850f1c7216a47a987510f561b8c746804104d228c49de896d20b2259c62c82850fae3d6c1ec86ff24c924060438f4d05b23a34020807d010a399c797856f1e75228602685990442393a287cf0704b63bc417280bf1d1a143c7ad90a91c0a286c4d194091dba3acc7338e5524a9143e783825b1de20b9405f80871e9a3a3462c88c71142240450e8e05009a143a50ec56105ca15d479791b122ce440c8a78eb292033a3462c905912da021c4808f4c84b7021c7a68e8d04d6096c77182cd143a2a447028063158a014c71c8c5d17463d6a62ecac500a638e4135825b1dc6021c7a682cd143a2a447028063173e268e0438f4d0dc621dc43e905912e60a0c4d1873097473164467887d173f4e6c79d4ac584d6096c77180871e9a0b3450e8a911c0a1b8c7468ac51eb6416c62c4ac5810e3d341668e8d008202fc37f85ff0a8e162c79d8f2f064e15bc7334a919d1a010405f8f07009a166485482fd220a08848db80c127fe28c47ad8e671d66017471c8c590192427a50ec0bf1e0e021c7a68a1b1c0a013417e850e9437021c0e18f4c84b702fc78380871e9a0164178825b0a1e165e0e18e048a1f158411080c1076301e479d856d1e5d096e02c8f0705e24584381829b017e021c7a6825b05a638142cc8c652241096e78380590e060bc414d8db7053a395c8b08f53141a38e47698f5b017e021c7a68e8d04b638142cc912107624efc79d425b8dbe018c01d8733055a25ac4b9841d1fda21f4155809b01323b741ae81f503ee04b47338eb304b604aa05fcf07010e3d347468db71e8e02fc70285890b2e3cbc2878f19139e286c77180591da62b247ad8ef10dbe0b4c8d74a1b810e3d3478385971e5e143c78c89cf1e8e02fc70285891d1a1b8c16c8a1b235e3bc250dc0871e9a02fc70282d90dc63c1c2cb8f2f0a1e3c644e78e8d1e8e162401a91b1010a0b9475991291cd601847ab83791e76508476349cf8e161c147788f57010a195e17291288a1f165c79780871e9a3d1c05f8e050b123c1c74682db0cae3b8c4aa89710a1e3bc4382841d1eae0dec81d4657810e3d347a380bf1c0a0b6c2cb8f2f0b123c1c7468db715923bc4385865710fa25cc8d391150e6a3d6c4d1cf531e7626063dd88211ebd165e7468f47017e38140438f4d0b1201942cb8f1905b61cb686293a48b2f021c7a687091d1a3d1c05f8e05040a162401a8f071b6e165c77180591da63d6c36f85eb1fa2273c1698eb31de202047374597840a378a05fcf470b2e3b8c05f8f2f010e3d343848a1b0dc63c1c7468981143a3c644d1892b12e61ccc39682cd1de23ea4526cf5714871ecc79d49a3810e3d34384804d1e0e172c75989a3028628be79d89b51ccd287616b897093030b1c17e8a1c817f3d1c2cb8ee314363c1c0438f4d1d1a02fc16382e705fa3bc44c08f18817f3d1c2cb8ee3010e3d34783804d1436163c03c80bf028631d41668ef11f5216f250ec9711e31286e0438f4d0d5f160c79d45979e0e379438182f3141a16c2284d0871de10a362ff8eca8387161c79d4095a0ba440a043cf07051a1bd46db80870b2e02547028dcd1d310256746828d010e3cec73380950386473474143e39ca63d5a0e1c6f51ce50256099803500be0b1c17f82f505d23c647718ef10a120f8c04a887703864164759828521ea1abc797856f8ade42ba043c28d010e38142e7cdb71b9a1bd42cd8e98810f3d1c1468e671d1a022402f8035040a021c2e782c705fe0bd478c822d1dc60f8c79d94210b0a025c47f88771e5e41642c68285158a1ba45d181468b9f399c02f80891e7650842c2809710f224cc47f8f2f1f1e1ea43e885cf0d3a3d7a47fc05f012e21d484c90871ca63bc48918f56810f3a347a38205006a0a34733805f0112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d4223940f256a399c1ae915e810f0024702803d0082056410780871eb61b7c03a8561003e3cbc46982c705a202fc78c40878c0a234200fc0091c0a36dc6e6858f007a3d32004cdb7010e3d340458ee3003e3acc0048f2f01062362004c041010e3d340458ee31d763c646db8057003e3acc7388ef1059e018c135912b1e8e082413881651b6a36e42918573013a399ca1580231c72031c019800910be253c2a7887710ea184c4418fed225a108420f81571e7604d406f80e109860c4c24f409d81163b8c0438f4d1b6e010402b801f1d6639c477887151d763c641678f0725aa38e479d80330add007e02080871e9a44ac7a3808b1dc63aec78c8db7003e3cbc4cf8ef1162e0b8c3728f06803f01040438f4d2256022c7718ebb011206b41158f471e32082437a80571b6e163446c8dc31d7a151c00f8ef11eb6178c167846d07b243047ea81a0811701040438f4d0dea015c6db808b1e5e16342fd8546811700dc02080871e9a44ac7a380890ae6022c16582d51e0e3bc478c906d011a399c759942103fe1eb447f408b8082021c7a6912b1e8e15cc0328549006e022c759861703fe4e7a045c08b1de201040438f4d22563d1c2b98037011202340408f19041218d4733942111fe3c1a045cf3b006e01040438f4d22563d1c6ea87151d6615bc733807b1261021e0458ef1010e3cbc01e85610112010429e8f3b013a3b8c0d881c300fa020478c8e6728423acc4da90ad24b102760458ef1010e3cbc38482d9006e15bc733807d0361022e01e853d013a0104045825b1dc5022e79d826110ea3fb43e0835d10fa25cc43b9059013a0b4c385803d0ac2022401b808b277a0c9c78383230f521eec3db8f5f1ea6144c2d48147077d098601e85610112098477192571e760c9ca104261813a0ab4020425b84b63ae204ec2d30e1600f42b080411e3225547838ee304e20a0c1308e39068a0e447ad86df234e21944b58eb3213250ac2b080892842421c04e8f2f0412162c7a342838e1600f42b0804110ea21f47f68973019a469c7598f5b02b20e447ea924084c3018c2b08b9e810f021404341b183623c1a0e1c2df1d7106c602080571b6e06c416d82d91e3239bc77141b1810e3cbc3848273007a15840208db703623d5c391837b22520b7477180371e7615bc73381c3025a04d471c942b04c20b1486741c3806e42020d8c0871e5e019479d8d370e1a1b745fb408784e600f42b080411b6e162c7a38f3b010e3d5c38287b31e0e2b2477182d9006e4ef44b9887d2782399c1bc8e6b05ca3c6410493bb00123acca158e38810f021c04ac2c722523c1a043c0871e32195c7834087807a3cec2c58f4704e615840208db704123c1c564837b1dc640ec3718037083a3e347ad80871ea61edc91a87351c7225b44b9905910fa0a149dd83d91d6605647b640878dfe422485c403d8082015c75e8f5b010e06c401e8e05012a3b8c01b8eb520b225b414190f91ea6070c39a828d8f6e3cea141c0951dc606c40208ebd1eb6021c01e8e05006e3ad482c896d119a263c1f285e30c021aec2c48f46812b00f4702828d04e6010475e8f5b0362021c36f80571b6e3b2c2f18601012a3d1c797858904121c244e28fd116ea3acc0198185032e020471c802f01d6430201ec28d0082015c03b803d1dc61c0c76582e1053a065c060403d85e23d1c14681b1010e010475e8f5b07ca0a0c2f1803d119a41644c7896d0d5e1aea01ec0411d7a3d6c75a803d06850a0e020828d010e015c87c8f53061a0a0c1a1ce391bce3c1a186c04100ae43e47a9828d010e41644b692391eae3ea478342f1851a0104a058f06851b010475e8f5b03621b7c77882f10c023b2c771830d10ca25547598e05041e0a32186c04105e218047658ee31de206c40438ebd1eb60c347028575006e3cbc75a866f118e3acc7f680cc861b3bc402082f10c023b2c7718f0700ae43e47a981b1010e08741468eb3019a235482c8283061a38e40a280c2851b015c2a386c902b201d4146802e861b0104178821d1e0e015c0d880871d7a3d6c18683b101790bc67a386af03621cac0208ebd1de21c2c7ad80870dbe015c8d3886518ea25b44b98eb320b221f41788e0500ea083c05e8f07061b0bcc0a28ee31c7200f475a42f188b2010463a8f4701120824185830d00122dd47658e39032e0d1486041b180823c640d88ee3055b02fc12dc2f11e0d06c678c81b104b63bc41728f06851b015c7fb907e84b73c6414681b1010e010475e8f5b0dbe36d46dc870b1e0e0bf4702803700c6096c7a38f69055a25b44b5897320b23fb443e808b050a0aac04d83e107d2138418981ff0cb1096e0d88f0705fa0a3402080570c0243e412d8f52851b06c478382fd0b2d06c60d88e050386021c63a425b9c0a018c3858037010e010475e8f5b0dbe3cec19387b7284225d20d8c269010e010402b89bd1b0a45f410d8ef11d66017403980790186399c7978f070a46051479d8e390ada26d4064803d168a24940d89124810f010416380871e3202fc77182d9059a38144de8ef0817f1c0c75c4087858e010402b82db05ae0b447028ee31de228843818ecb032e0a72020c0871e9a3c1c05f825b1e3217dc02082c705b60b5c1688e051dc63bc402690a914421c0c765829b053a01dc1a1940320924ad2020c0411e5e17dc2878eb300de) (ReplayFast.packedGroup 6 0x24792803900c23acc4b4853480c3002479280611e5e020477190f51e8e44bc7ad809d055e3a3204ecf6705ea3c1a030c0811dc609c400f8ef1059e018c0048f250072254c7c3912d1d660d7420e809d125a21fc030809b01323a340fa812d00aa056405f90d5025502fe0449420813b007c284408180d6020443b808fa06a021a046d0871e5d022e7788f5720723a52043c00925023c92040c01f1de2018c0048f2500d6357c74682cf08b200e404492372776026c04c8f471d6607d40ac90f51e5e3ceca108a5b00321d043e18611124a42fa035c00917363c9200fc01f05d23c1a030c5692749007e783801f1d1a0024792806b1c0a3cec2bd808700c23c643df8ee30102010c83692d51cce38e402f80c9012e21dc81a88830a6a037c35b8532810f18d4a10406180d638140468eb300c20024792857b0102007c7468043012e21dc81a83e71eb60bb40438e39011e4144771408780123c945fe8eab1dc63d4c3bd922a810301ac702801f1d1a080c0fb8f19011a3aca035c0091e4a007c74680431b6e34e403b8ee324620d740358e390c6a399c0648f3b02623c1c7d48f57010203841968f530e8e15842ca91751e5d02063778887110a25ec48d916517fa3d4c2b0874680d700247928db71a723b8c377807724621c7472884ef083a007c746804700d641b41c38383027e2e844a88b1f01763cbc2b0859d03963d1c759806f010d01ae733804700ee48c479d806b01023cbc2ca91410b790206759806700123c946db8d391dc61bbc38e8e51083a01dc00f8e8d0a92158c0438f470b3a443404080c0810f185c8514081803e3a3438e82270102167487d8f5a80d7011c0048f251b6e34e477186ef0e3a394403b801f1d1a3e4c7978563010e085c7a3806b0469021e0d78f0681030024792856307ce01ae48b90991e0e452402ecfa91ead007e38e8273003e184402e8e0505de01dc72880491f223d1c91884ef0c2e083c2b88f99021a3f9a02ecf3b00123c946db8089007215ec02e8eb300c201ac7718ebb162e3d9c78c807d1eb607f4a1086eb01c6025a035c05d1d6600247928f3b0af6022438e8db700d63c64783906d1cce508405f82bf087210d42248f53014e29847ab87b91ebe441c8bb888c80d7002479286ef0af600e407193ba80bb3cec38e82731b6e0564046808126023c6458b835d01163b8c02e8f2f21ea3d1c104814d00123c942bd803900be04cca18809b1c7221d4027888922f600ba02ecdb701022c5c771808d1e321c74980808b02b200247928f3b0af600e404482730a920194a188a5b1c72399ca10804f00d602642d0887704261f0a00fc0091e4a007c75d8ee31e76021c9188e6b00ba01dc7978e050ad2152c04e8924810f0024792801f1d763b8c0468eb3018e38144de85610b2a3cbc0378086818f007c75d8ee3018e053631a8e6681c7248c43b40c79e763c1c05fc13300123c942bd837b1eae029c2248f52814f4a043d780a680d73cec09980fd00123c942bd8089018d007e38e80091e4a3c6400f8e0500d618d47338f3b284215ec05f808b018f2b940a683a70e8e0dec6398f530f5e3d5a05fc0091e4a15ec02f80391cd64c047978eb303fa45ca035c01f1c0a3c646db806b1e5e16440428e6b1e8e2c5c0458ee30c6a00247928e051e76508475f8877013b40d4828406b8ac20024792801f1c0a00e478c871d00ca01ac91093011d6607f4a10917280d718d478c801f1c0a022c2b0806a811736dc16a8ee31e0e015465f836f06ee0fec7fd406b9c0a01940048f25007250848b78098803f09cc03b804924620d7400f87f302b215c42b08595005e04b40878f2f018e399c035915d0a95007e03b92310e3a39442778db71a723b8c7598e3f08a2007c2b085951e5e01bc0048f25010f152c54e8924803f012413980770e3a39441e8802f095e48c42778db71a723b8c1778f4700123c9458f80c1021e283c00f8f2f1f220fdc0719110803f15242b2863d18e233d413d8ca48013007c7a680091c0a3c1c19585ce807b0c04783401f803e3cbc0048e05008200f42b080871dc6022c04e892721ee3c1c05f8e6700d606c403a820f0ae206bc0968e390192041c1288f99209e184420e81571de20b348e54157803e3cbc384803d0ac202fc73380091c0a022c02081b10ae204b479d8075010e3b8c783820f035e38e4064915f06ba01ac3718fa9087a055a0d8c0091c0a007c05f8f0703622a8c77841b1803e0024702803d0b323d1c30b8eb3013a24ac4b9892d11ba022c0438ee30ac23cbc02082cd019a472c4c48f19083a3d6c10d8409090d055e7ab80011a6d02fe0438ee3003e3cbc0048e05007a3cec783808b0dc6010402b8073064e050c77880bb0ae23ea410d8eb31eae0004a06409d81160024702803d1e7616647a38561003e3cbc38480410b9626d47598e670ae2050c783408b810e3b8c0048e051e76007c797808b12d642644da8e67064e3bc41738f0681170b1c0438ee30dc600f42b0801f21ba3cba043c03d0012381402080871eb618141c8840f1ece3f5405c81a4810f00f42b0801f1e5e1c240048e050b323d1c0438eb30b9624ac4b98f3b131218541638f5308823c1a043c7030012381401e8561003e3cbc384804100ae36dc0ac8075041e417c06380871de20b8405d829b053a102c09690c907f6)) (q (ReplayFast.packedGroup 6 0x21ac030804b1dc6178478c91c51d66019c851406180ee09cca00802f03b20f440b1404980921fcc017815d0c7500fe6f382e71cd604841bb835d22ce1074394835b1cce440c308807704e600147a6940b0c563a34759815300ce00fc78c922f03f20f440e2802f1146012c82c85e11dc500fe6f38e3901920024792803f0a4236dc4be91211dc604b41348736807b00147a680091e4a1c2c01e8ee30096018416382d11e323c1c17b8de51eb63d4c0398f2f00f2030479d8221210a3d1a039c0091e4a00f477180051e9a01847838de51ea601cc71c8eab122e4264163804b05a23c646c28eb30e16172c7a39105145d01ce01e8ee3000a3d3403082d11e323c1c16380091e4a01cc9ff81451e5e07ec7a3406180c23d4c01e80759dc601ae6f28f0680c300f477180051e9a1c2c0048f250dc20184398896d206a3aac71c806b1e5e1e2c039d143028a3c1a035c0091e4a00147a6870b0dc22d9c030c005051a3d3201ec0051e9a0b34047896d0079013e81a87d8807b002442d8f24803f002479280051e9a0b3446b400580123c9400f8ef1000a381401e804f00d63b8c78380611d1a01cc10d807522fa030c03c81451e5e38e4843911917f901d600f8ef100d63b8c0028e05009e0024792859512323cba039c0611d1a01ac771804f000a381400f8ef100123c9478c82c900ea3d1c03985951e5e23e455a8eb280e701ac771801f1de23c6416480611d1a013c01e80051c0a1fcc039407580d63b8c00f8ef11e320b240028e0500c23a34024804f007a167487e80739d023aca030c01f1de201ac771804f007a001470280091e4a018478c82c91ab6319c4638f4721321674040808c80c3007c778806b1dc6013c0028e0500123c940308f47284a245c84c80730b2a0232039c04f00d63b8c0048f2500c23d1ca12891b12f201ac7718f0700123c94377803d0e961ea43e387cd1eae3d4c3a8876080c33c1c01e80051c0a00242ce93ff00c21d2a035c04f007a001470280091e4a1bdc0258e3d1e5e01ac7a3859d00ea3a34043822105ee03043a48f5b00e61c5c1f38e67011702847ab4087800a38140358f471c923acc2ce804f003e3bc478c84530846343203ac0051c0a01ac7a38e491d6616747cb804f007a007c7788ebb043a3c6422980c308462d94630846b1a0a0ebc783406b800a381401e8e3d1e5e3e5c138804f003e3bc40048f250c82022c7468ebb1ece01ac7ad86110c7a1bac2f390bf00ea05642b8892501ca40d4043408b800a381401e8e3d1e5e013c00f8ef100123c9421b9086810f470471c406b9e32007c77880051c0a00f471e8f2f0e2a3e5c17d84cd009e00247928f671eb6179c9d58eb31b823e648e89294809f00f40048f25009e3d1c2bb8f3a807b001401e8e04809f15840278ee30dee01ac7108f2e80d700245cc404f80d63c642b080091e4a013c040c0091e4a011400f8ef10592001470280790e3643d48bf90fb1d663a347ad81f902a617b4761406b8ac20014702800906061d2c78393ff00c31f342d7404f969a3cba002c0091e4a2e6c0308f19003e3bc40048f2500d600140278e8d01023b8c37b82f902a23c1a040c0630dde0b2c935404f800a01ac0308f19003e3bc475d8ee31e0e0bfc3e38081009e02ac7a9408185fe1bcc0a8404f9e0e0b2c0048f250dde190403180391b6e3d6c2f3912f145a2d0c48b892103ea07fc191832d1fda21fc4358eb31c72495c1428159009e04b41ec81a1034e0ef4123835d06fe0dd430382a7096a175c20e8f82800b01ac0308f19003e3bc403180091e4a00147a98f070102021c75d86c90de63b8c7ad82cb0bce44bc5168b43122e07fc1968fed1d6638e4a15808a810f3d5c0028f530ea2002479286e7003e3bc4387806b00c23c64031803904d614846da8db901023aec77182cb010e3d6c2f3912f145a2d0c48b892103fe3fb44b2886b055646943ed828506c61c4447a8432810f007c77880611e32020475d8ee305963d5c0028f530ea2002479286e70e1e018c1358521010e1f5c4b2891720a23cea043c40905fe20142f18a3303ea2d242454081803e3bc403580091e4a00147a986e71d1a3dcc031926b05963b8c96a8e3900720814490887f12c10016035864100c23c6400f8ef100c60024792803901020b1c1658ee31e0e3aec1a787cd26d20d1c7468e3907b2101c2f482051eb6183c1f3891d1242227443f8005012e036c0968b5108fa0f0a040c06b00c23c6400f8ef100c6002479280811dc63aec746926b0dd63d6c20393691e0d02067ab8f3b003e3bc403180091e4a3c1c3e680611e320bfc3878039216639d471c8e67069605040439269077901ae0308f19003e3bc40048f251e8e01ac7718f0705fe3cec0408f57013a39cc9dc8f2e813b002479286ef0de23d4c82887af0ea240c2040cf4700c23c6400f8ef100d63b8c7838f3b05fe002479287c70e9641442c888f7122d01ae0308f191e8e1bdc17c8e731e5e3c1c0308f191d763a3417c86f7003e3bc403180091e4a4b5471c8f3b026a05447ab9087087624943d787b5206a3d4c7af83e710423d6a030c01f1de2018c0048f2500720b3c035806111b621f4495923701363d1c0fe8eb321ea0232030c01f1de20b3c03180091e4a00e40308917124221fc91b809b1e8e07f475990f511ed018600f8ef1059e) (ReplayFast.packedGroup 6 0x368c6ab805f06c2366c4a585a910623adc6d487b7156d017e2b0827304e2362c6c38da31aae495c43b8879206a24cc94085cd1b36252c2c687b71b51013e54f86d1009e20dc25685ad0042017c83d905d0abe16da02fc6c9003200ac36b8547256e4df2027c39700be0e7c2d88821104a16b4027803d00060fac80c84f50472355c02480211ada08bc1cb812d0d9209cc00c82710a0635ac6d98d8b1b0e354448486ed019623f41f087db050a2334467898f10fa1fd492b85e30ac2151a02fc397009e00f401f9246809f03cc4ee404b803200ac99884710346292a01ec04b00860e5c0a28143000600fc096827100be16b42de8d871aea35ac4c180c91b521b8c24883231042129c2568397028609cc13b8271007a20cc1dd82fd01663654209804e80bf012c1cb81450286017c02e85ac80bf16ec41b88252031017636886c91b95012e0258396809f113c09b4043807e0eca001c03f0766013c1cb805d0286010c163827304e2017c25386cf000616f441891631b51017e01f804300ba0e5c0a182c700be00f41dd405f872e09d413b8e1b051d013e1cb805d0286010c163803f0a260e2401e804f077609cc13a827704e249cc147404f872e1434027405d807e09cc13889c70d4d013e70d83ba80870b1c01f827304e20e247728f4f059a3bca01fd3a900860e5c0a2803e809705142d8404989ba137c5004043872e0ed451a403f84e609c480287d10d4d00f6139827509ee4e3201cc7950b7900c6139827113723daa00fc81d101900260a9806710b1001603380c90e6d00060028f4d00123c9400085791e7500060048f25000a3d3400f8e051e76000443b90352119000601f8f19000a002400f803d0b463cec7838f251c0a00e40008f4d278227847338eb30086018c778872906f24c040188a891ead010e002803d0012007c2d185a71c0a00fc78c8f251e9a2784759862b0072000479d93c11cce026c9cd81f5040638e43a08a54807f0014004801f1e4a381401c8f4d009e00140048f07007e3c940008dc71e9900c602f8c54803f3c1c00080091e4a00147a686e1003e3d4c79d87b700921cc44e0865312da25ac0188043008a38e481a8fed1d1a3b8c0a283450a620e4417989a11eb615c420285e71d663c647a380cd043a25bc7784049800a3d34385870500ba3bc200fcf3b1bca3b8c0248f571f523bc400f80051e9a1c2c0048f25008a000401e804b1eb640947a385930119012e0048f25008a00147a689810002002479280051e9a1b84494404980123c946f28ee3008a00040028f4d0dc21c14494800514863d32000c03d000a3d340248f5300023d5c0258e0514860182025c04b1de20b1c0028f4d1b6e0b6c16c8f071e3201cc771406180923d4c0258ef1007a0b1c0028f4d00123c9403b80611dc60b5c7838f190b3e164c1108f2f1e76265471c8bfd276e245c733909906f2467c21e806f1d650186024806b1ea5012e0028f4d05a60b3403a8e04800300147a68f0700023bc416982cd1c0a379477140019e0e0b1c0028f4d1b6e00040398fa91dc60b6470240499e0e0b1c01e80091e4a00147a686e100923bc416982cd05a238147718f190b3e012c17b82210b26262c7ad8f2f1e76399c3db89b5276e249471c9035068a439429c84051d19012601e80091e4a00147a686e10002012401f8ee305b238142cf80771f5208844ca8f571c723cec3d586da809300f400082c700123c940028f4d0dc236dc02491291eae1c143d58e6f00a238e40d98eaa800300147a68f1900021d8a024c2c7000a3d340048f251b6e0074009807d00ee02147338e051e5e0b6c78c8e6d00920d1419c8e392826022c75540499cda0a5c14d83f50d861b141b882bf064246ea01ec03d1c0a01240308f3a80e71bf41a3916105320054009840107ea0b0c1b886cb064246ec15e4061800a3d3416c8ee305a63bc478382c700c21ecc3db8f571ea60254009916080c3018479780051e9a002479280390ace359c4b64061800a3d3416d8f191e0e00fc16c8ee305a63bc416380091e4a1b846db80851cee02541a68f57280a38e2024c0091e4a00147a686e10092018479780730e66273c783407380123c9401e8e05007200147a6804f809e25b2030c0091e4a00f47028005250a3d32024c03d1c0a00147a680091e4a018402492851e5d01860048f25007a381401c80051e9a013c43b40499e763c640048f25007a381401c80051e9a1b849e089e11cce3acc2da8f570e0a1ecc39986db12da38e481a80491e8e3dcc91b8e8d1de209cca154049807a38140028f4d00123c943158e1722061b44778942b1ec2080c746403f800a0f8c7a6403d807a012463a403d809200147a6803f1e5e1c2401e8ef100123c9417082eb1dc63c64030939312e22992030ceb300de00147a680091c863c92024c03f1e5e00f477880051e9a002479280611dc60b5c7838f191f52379c7ab8e3900e63d1c882804880e700f477880051e9a018477182d71e3226f47468f071f523d5c01f8f2f0e1200247928915122e42642e591491d66399c10a8eea80c300fc797803d1de23c1c02580051e9a00247928fa91bce265c7ab8e390093399c79d87b3276d00fe783803d1de2440c308872900ee09cc0048f25000a3d3437082e71bce0d6c8b38e6b1cce1074090803f1e8e012474689151242))) (q (q (ReplayFast.packedGroup 6 0x93c51f85a91bb6375c481422fa356286410bd11f205e468c09b9052833346ac2938525046607f434881b70332251443688c504ae126c482868713e22a64264884d26ba44c410ac02d136d084e82e85d5047a08ec10981d70ab64182109c04b0042150c30442098a860082102c1c105663ca4310420381f6439a0ffc6ff105102f672285f080f3013403c80bc83fb1a440cc8f2925cd026e0c0809a83f712f423491ad1fb107de1e5847323010276235846308d228dc51189fb14f6027454641e98a76486c017877f2542045a0f1caa9033a29da0edc0b5028d070e4d891b513d506662938523036e188204ed2a70796133c2388199252a03440e1809d0315070e1e5847103320ad401041bf908e42aa0d9c4d72646066c11b8685275a023ca2785d9004e01dc8f285bf0aba00820d8c3cb279106be3bd842a835715242dc41a189de475a0cac53b0cce476490d85ad0bb2175c02480e902421ce42d34045808a117c2318cf0808b2d8c22d8b708033011400c415981e24ea20abc4c9286d05562e3920082a305440aa8b2f02ee2dca0aac16d02e22f820a8cbc316be05bc6794003800651020a7c0030cf50536001849c828b000c2474143800606fa09fc0030d2d04de001942a826b000c2fc41278006227a090c003285904760019418822f000ca11410d800650ca07dc003287903be001875481db000c14540e5800603ba071c00327e9008e001802281bf000c99c40cd8006212a065c00301d9031e001924c8183000c6b240bf8006442a05dc003219502ae0018264814f000c43840a180061c9204fc00314c5027600181da8137000c23240998006473a04bc0030fc50256001856a8127000c9c7409180060472047c0030f3d023600182a88117000c8494087800649ea040c003270501f6001869a80ef000c093407580064352035c0031d21018e001904680c3000c93e404f8006078a025c0030329012600192148087000c909403d80060432018c00312bd00be00190748057000c0d5402780061b62010c003005d00666e486ef18c500368a3882c8007000c00680190042107430c80030056010c00682c70da210fc13886c90e9215841c487c5025a3b3c0248efb1e023c0c2cd80a71ded008600c804b004e0034163848880331b44364800304e600341388faf058e1d242b080430e8a1f143e580270032008401e80311ed63edc7d98fb90176166c09680a71f6100f601389d3001a000c23589ed153d009e001800d1456010c00682c700061b44364801904ea09c4013803d005610fc3a48fd7009e018407d80490b3616ba030c6d10d920034163802b0e9202d4024404f9ff200f6025803d153d012e02180030a16272201ec03d00930034001827304e23b3c77382cb1bf100f627d800d058e000c241841d007a1862021d33b000614da01ec00d058e000c36886c904e609c405a8749212d00ae006827104e6000c84b400d809e000c4f689f9153e28d40248061001a000c01e8d911e12010c01584d1009601aa015c27100063b3c00c802b034209fc742404380063c246c8891f003200ac138804303423a1404f807528ce4bec031809280eb000c3bc882500d707a480c4043800612f4281890b11623644268901903d21de4001891f003200ac13893310346010c74292a313a605bca338a468097000c139827108b2354c18387cb0095018e25e8501121622c497d82410d1205b44e8403d80c2003401e8061108a4cf400c802b0342018c53c816d13a5018e0018e84801b000c00c802b04e2018c0f4800d1d9e364478490191046134478281a1247a3a12031c6c90dae214c85b8779266a20a432f85aa80c328d4031806100d60e5a030c003123e0064013806101f501ce2a385aa80c3000c0304063953e012451a800300c617f41cb406393f2018c23f845914f20f1c5588689097a000c138891f14a23b3c6c98a6b09f901ae00180b3029d018e23c8a8a80c3437c1844049946a0184001804900c6136c08b89ac80c7000c4f6806b14fe138c0318a0880d7115472e4049800627b40488049135e01ac2638a5709ca10bc504406b800627b404889af13d2006401583dd08f211c44e68a6d03422062024c0030122006401584df00d6275c02489a9098e0f7423c84711386068440c8a0280d713745338063a7c60e5a030c003123d017e267824c80bb41dc7ef8fca80871a243458aa6807f12e41d44033895a2102001c003006500f601e8a9e80071de40198003108a51749a2403d93962ac2019c00d000700f401f804313de000c81e83ba800700f401f8397000609cc01586d704e236f47798ee50066017402f85ab1052099c2dc868520de4534296405d806600f41cb8dbd028a16b402e85b880bf3cf409681471c0e16a41b08f26806700f41cb803f1e7a36ec6df82711dca09cc77986ab000604b407e81430282381c2d88e3b0b5a018c0198f1b05fe3d3c2c38c5a806709cc7798e0700c600cc1388ee508b20c2c02f882d1eba134475a83e5119e29cc53a887d0b82026202fcdbd0d920064413901902aa1c34798858d20de151a027c4d7073900f601f83b3072e013c0a0803d106e16f201ec397009e050401e8003007e04b436886c90032008402f9019104a16ac030802b0dae515490d937c80c3151c82e855f0b71017e368827304e2129c2dc8d8b1b0e) (ReplayFast.packedGroup 6 0x24244888fdd120e1a8c12c92fb01ae04c4320825b04c226fc11280a9016a43e42d842ad909a2a82097c00704b61a3c0cc80630d1246ac2908523042a1a84919833712b222c412282431b4e36746d086290b16189433986111b72007c6cb85231b42003c00581f51c3e356409782ad038a10742168d8d232240ea156c5231b421afc35e88a7114a266443d880d2162107421682c722ce363200fc00b0d7a109c51288a9003d024612d819900c61a240488dbf042902460cc85231e62001c2a880908387098412d409180c6096c344868f0a4a149c11882ad0d02244c4f780910986033c12d82c30c96070a161c14d151d033e0cc91968123096c524864b1489001e12d80070122033a156c1991b7d024612d868f0332018c34482310a4e1494123809102ca090c45788b11206242c24d82ad0a062a8215fc849014d0ab60cc8521109a0ab43028dde848f018c25e84c1154229ec106c8010559024612d8007155e19244ea86410d1e018c34482310a4e149410680d7048a22bc4588fdd1206242c159849b01222a32106c25b000e2abc323907b1549024612b81ad044e066422c8477048d001e003806304b61a240cc8215092a1a3c24d820d20822a82003c06304b61a240cc8215092a1a3c35089591162090c24d893912ae24fc35f85270d7a148c5579449012239ec40589931132263400383ef1555001e031825b0d121afc290800f000e149c35a817d0fde17ba106c1990a4221341568ddf0bfe37a20ccc19905860834422810d0d9a1b4c15f8aab051a0ab2161c199108a3cd215fc4cb01550a36031825b0d121fb40218a7b051a22e41f7420d83322114265877f105d0666106825b0fee066215ec02f1051083612d81990f52128410642af81ae4ea2156c4cb109a20b2155c4bd03821a4476442a98bb64b7a019c0330d090a9e3c6851e85371dc47e442998cba084a14bc5410a8604340fe85bc851b018c290852702ee17d2031d1ab00c62aca145c8a903890a1611b94550d0a50742ee8074815b02b43b280a300410a0e027825c84ef401c33242659bda097a09bc5d528aa37dc09b907a80c7018c4fd42038e3209c43a2406380c6099413b409d89ae080c8fd809d049109fe0eb827e814b029413fc0f5205d09de3208261019e09d411b86850bba135c81780f503ae18f413985b684eb08dc34285dd0bb6135c2a885590ab601848fd80f5049216cc0c786f9100903d607480f5004109ce41980ee84e31bcc3788a3e84cf156c31c426580c61ddc11b89d50c924174557426184c22752067caaf0c862aaa023c0cf044a4ca4023802084c319345554255920e02f2101c0571d7a43e451f419d8baa2004998819d0c1a4a9a04ec5a9147d018e12d89fb00c6053455082551556085c511809d15722124889876b0eea080a04ec4df0d1e1a1c423809d092a0d4c8da89be84ab19a44fd42358f9213cc40b83cb1d36115c204872300c1018e0318aae845f13e440b9352842b149c29282330d1e1472104c0fd28a908162ee81dd030e46520f1d05d027e08f411d8d9b022a082205ec84727cd018e4fd91b500c5024629385230409018e03191ab012221149ea8215108a4f5434680bd03332a844238ab8817b2114889852124fe468c81781650b5236646ce80bc8123018c0cc8090817b2aac29085270a4a1a1c05e4199a4fe468c0b2825b0d1a148429381990d0e17c449c909c833321444d98aa90b8e213479e4091a3560244559409ba34640bc90f809a81232a8404881990d1a148429381e315521a1c350876d12b1078e26b85210a4e4dc43f68aab0d0e46cc35041998eee018a048c0630eee1a340cc85270a4a126424d84db09be137428e86871506284c0488a5c833326fc34685270a4a171c352895712c6244c28184950926240c3438aaa813703a404d406380c6275204ec5270a4a08cc28e4063813a06dc03189d90372279c27893628267149c29286a103c6255c24a84931205018e04e81b703322aac51181b9035a2a347cd84d72346018c03f813283fb07f4342420da6ba2ae2105c7ed2025078e293852506be126424d851c826714842918f1d0c023caa04ec25b0d1a066429385230c422514456813313f6027442281e314463dec22c88e483c702740cc825b13f6211429091a303c647a454993eb0c0a3c820f1c5230a4e1a343108945115a468c0b2820d108a211c23493d503c502760cc825b13f604cc04e85230a4e1a34310886d12b61a94105822f02ae2a4a117caa109ae08ba105ca0b226221444d585c7143d07f62ec8074813b0664555825b0d1a148c2938621033204cc4a28913013a1412099c5230a4e1a34310886d12b6251445688c503fa0acc099814d13d504ce09981c3829a2a4a099c25709ca136412a8133038633440b2820d08b245c2099c1331502296426b9323028504ce66884c902ca082c106813308b24db4352422f89d6000a0ccc1992356149c291822f13e227643468261108a08d2130d1ab13e21a1c0cc89d90a42149c29190ff100e39ec4a089390be205c44f184d111e5096e8d58ab2848f14045504235a83e255c49f8621035a447a117c22f0d0e1a3430885210a4e148c11a91e922263c4c3f686f90bde24dc49f8621037201f450342358d0e135c2f191ab0a42149c2928845283e19b44ab8959127217c42f781650fda)) (q (ReplayFast.packedGroup 6 0x1a3c4399438801b0b8400180c523d2462c37c927f1ff220143ef91a309963e740ad902d046e053c274851b001a0dd441e414f868213b425a40c5800621441728fd505c2000c26580c507fa121c273814e85cb000c170918b23d240b48d1823709960cc40ad84cb031213b421842e1909a000a16fc06b1f15053e265814e85b343cc6a5429d88d205b43b44003a356000a0afcfdd097211a494b40039a96000c0af8255908a4cea045d0890115057e6968255053a057c590429d91d2000a130d0f302610956206800282bf2fd410a8c4a826b12ec820412991c212e426e831318a61c42001cd4b0006026616c8d2c800704d40018b210132057c6958bf30d120b848268cb3116e136c094920b1a29057e04c81351642171c12a903f02bd095659085c7013204d45ec8255193a4804347903f185d095609a80991642171c18b84d517b21a248268c2f0d1e1a8c4ab89591fba22c43c2901304aa123427182451a0e035c0a1870106b109563d384f7053a09646c880fd106a0e4a04cc135164202642e38d2b17e6337c25e868909ba3f4c2818cb30273242c88488b125750266696813500060264590815f17ea1a2409c8c8927ba095445b41398d123f4c65a40999a5a2c8409a800302be442406b80eb01ee026412f80fd0272223c4588bf50d124a8a12aca9704c104d659082551a5a04d416cc8471a9904d609a87a7164234b416c84df0d1e40bc06b85bd01fa4f7a09acfd51a5a000c59082d90d1e0b7c343813509764d446704135991232a450b819102690b7e80a88fb020212ec64442d9842e312a0e2c1c5114a004214ec4f7096a096407e91910f4e0b641c940038006352a0cdc10d205504ce26b8237033604ca001cd2d16420a7400182551a9a211c0af4003853a2c84001905301fa095465a93dd17e90a766968b210006085c81780d704aa35344238cb5189612ec50b88fb19c21a1c0d98d428083176402041ef89ae08dc099416182c24c72001cb211faa000c0f7829d16fa34a4016801b19fa2fc4623884508d2016c26f88550cea350402e90130ffa050c689429d83de000c7ea8d2d16424acc172815e83df40fc001c1ef1faa2c845be8d29005a337400d8cfd17e2211426e84b908d24f140b693951216035c477878520261fb4001835507e507be3c28d2d1faa000c92d933103dd061e3c08771004d000e59080031faa061c5be8d29005a337400d8c4719fa2fc414a8845053a04040fd867525c1061e6a28b21030e0b7c172c5c705c32fcc10a8c4885bf2c840af81879a56332c5ec8c2f0b8e1a2434794391fba27bc4ab904282bf312c8558bf48007352c0af83c1000634b40c381ee856b03dc88441ef99fe2dfc6708bf509ba1a240fd418789f208e426a847107963a7c98d87ff0ff6025a001c15f078213545908f13108a35340c38d2d09f22dfc14e8003258d061e11c847105120f2c8998411056a4dd418c81870041057e27c823920464e2c0f7815f05b70cec88442d988861f9c63b42d789820912056c73f074202b4914426189ba098216ac60f052f4eb414b42d389020ef2168d19122ae1a12167d199059b44d490642cb82ba419a14ec46919fd03e629e85aa801313dc18b929b072a334c07c84d3046e00241ac86c72592015414e4009846e134c07c8cd3096a15341ac4007800e0022002c0070009004600380108593001c43442c5800e2162161c0070d810ab6003885c852b137c26e8c16851b43e42d6428b87360df2130c4db1985096e26e8313250649b212ac5c71a99091e9648f888007000c8794215896e4bda0e1d1350bbd066627c823909961454426926301a6454487f418989da14a209ac0d7049100ce268875d104200ca099c1fd026904c63368f48825f212478940ef8ef608e480993a90b56422437f906f01ee021c06585470aa616da067c2950825024607c907a80c70c5c2e4839528a101060c48df68067106413c93ae801f21247fe4007801e1904003814d0332018c12d8689154200cc0208261155635840e992530c9626fc5348aa51fa61544529863d256e404c409879b051901060199327000d00ce12d8aaf0d1a001c21789bf006623a455c403380c6053455084bd000e066412d868906a6137481f8a68801f003c55c8063029a2a8425e80070332096c81f8a6909ba10bc28189bf003f0954488400f91d2001e0038a2280171bd4086400780c6096c3448199001608546d380070016018c12d8689033208540a684950d1e1a844ac88b10486059424d83370c2214842918d9d1b4218a4020801f02662a82005c00700161754320800f01524894048882d0ff200cc07781170c6d02a62ea882f0123129c342400f855a002c1238849000e137c005825b0d1e0664031868915720d4c4df852103c5002e0318091001e002c25e82ac801f024426f82ac80170244156825b00163f347ee8909019d002e048812f055a1904003825b0d1e018c34482310a4e148c29281ad0016003c22c81c3044e059412188af120635448a68da0801f096c34781990a0224247ee825901fa20cc2de400b812204bc15680070c22096c347819900c61a2411885270a4a000400585011212242c48188b10152090a005c6bf001e002c35e8201084e0a2c40440a98a42367400081ad012204bc15680070c22096c347819900c61a240b2801f0a02) (q (ReplayFast.packedGroup 6 0x81e7e784bd0722081c916439da7da2e9a0eec11b0f610626276902303ba4d3c11c84cb109a06248b88515107e034c4078813096a11141eb836307790e6e5aa864d195d0d5669a835483f307e439e4397908e4b1a155c4e305550e4634489fe84271304109429784720a5a13fc643287d07360e6827e829f011c0a7438989de2a1a085c45b02150e1e25d88ec8707137c764437f898647e21bec4df282d0de6344869e826b1a1c09a437589ba137c60e436f89ba137c60d436390920a9c1ac43619286289a1adc689097a0d7a1acc4d1008620b21aad18716e90d464898346869f2274008434d908e339a1a5c64d17dd0d1e26e9396868b13443ff882a868705bc676429f809e408a02ad07309762bd2028c29f00aa01441244341a0ba3f9219fc33f080e20aa19dc2710e85011e02389ee8673155438c863c8663176c03c432ba1424ada184c30923f90ca63e4881726bd0c9e2ea8d910d09011e426804686333ef47df857d1f7507c60f88df11bf6081c6ff428b8d060a2a0d4c3d503510bee34793d928710a6e1ab86fd06a10a2e3f484b480531a24325802884270f1c0b684fe83bf16242be8e0c817f137c05f413b962604ae4238b24808f351402340c38f42516a05fd2bd2871011e4f7829b109202fc5898047025627dc0959207017e011c80987ff0276030c0ef82128187198c0614213817e403402390130f0a02343b980c70ab216fc2d880fd01ae47f20efc5c70b86347a0ebc4cd200102fe14d80472026075c3208fd5017e4d0404681df0ee6010c2ac85bf01fa3e020ebc28b017e011c7ea920703ee075c7a482fb0426411456b8ae128aa0bc625e868f01fa4bc412c41d7a40e404c3ff813b0187404c3c2808d0ee6031c2ac863d0b7e075c061428b817e011c191812b1e9241e48fb82f905e20a2c2b0853b058e0a247938b431dc904ae023869320261ffc09d87fb0f0a077c04680950ee64adc0638559243204ac2df42fb89b6137457b428b89123c6c57182fb15cd04ee419813a817f02fc023828b10024cc43b8878101f63a24154808e851702fc023831910024cc43b8878113ee03ec15481870baa0a2c08685590c7e04ac2de4319a64e02fe05f829b8632011a05fc0bf042a0a6c25e832727d23072193c0bf0d1204e2184c0d722110bfe38d863c817f3f5405f82ff12ae011c7ee830906331e9c0a287ff202502fe07782ff12c6244c0238693207e141422c90530632047c05f911f009e03dc193853f0b590c9e3398efd07820a248098785258216ca05fc11f024a362405f8021052603dc3c2928886333f54177945501fa4adc3c3903f05fe258c489895711ce367c5df4309977e50e45cb42ff808e0bfc809808d256d0bfe7ea82ff0d0e2f842e182ef0d490bfe7ea82ef0d4a1a842e1868f05362e32177cbe70c962fba14dc04703bf404c04687ff255204ee3b980fa826f023c0a240b18d121a1c5eb407b8cb6175409b93f6808f01ec023877b09aa20c43fe87f90196021c2ac85b680f7011c3be81df0162154495b94550f321e3c3c984d52752404c2d590cf027600c403d82ee8163011c3be80b083bf03bc0234151963a0fbc56b4047808e054414c81df051612140228d9520b90a2e26a87c90f361e84017883102f2061a0efc4d50baa203c4098833030e0a6c017883082a336f482e40b1a0260ad4145405395ae0fbc5824047856a014c02386630f0a0a2c8094047808e27ba038c07500e1011e0298fd501621e14809920f1dc2079c0ef81510c7a06a441980310b7e011c2d941df8aa2077c145cff10b55079e11d931883bf03dc2d9804d00ae0892058c0530f0a02c40a8828f01d616c20a8d0131dc2483c3c280f70b66151401888050fc218da058c6310d0a08f414780f70b6101e62db91f3021901be2e38c5080a701bc6559211102e014c2a884d528aa1e1480985b1018616ac0f3813b0fc218fa029c06f102e3f5434987c90ce61e140588079243218ec2ad85b50bba16ac2d8805300e101e63c292111956079c06180788163069405840c3a19e16c203cc1df03ce205c3e487a109e601e2058d27506323a2a03cc0710b7203dc6f792cd018601e417391c70b5e1fac0c34071851603ac010406f80e23f540d28485008a3a1c18c81510aa23c346ca85610c220bfc753806f0a9624944bb92b72026422419187a11e1e061c2e380b085ff365431340b18d623c52038cfd5034a12140228e8705fe13546ca8151061201c48c8830d1ad211142ee93f680e33fbc2a88ef50a0a0f044848fdd00e2447c31e902110661a3c8fa92e080e30b1c7f785511e1a15840d68fcd2042414c97581dd00ea3ba40588071142237ec43a919a82a33f540d28693090a01143398f111d0e34d48c3815086332aec5698ac702da2bfa186c3170651002e2a892b71fc6002c2d24309890a011478843018d1e403a17fd0790602011617f80451a150c1e5ad864d19b50c0e34786a312ae3f74a1c8cce85ff011417f4301a0f23c2a17fcb6b08d233aa17dc46115850be61788b1c85ef0f2c22b428b85160082178c64d15950bbe2ed863e85db1a94449813c8517432406a4015802a069c12440638516018a175c5db21d10b9625c82c0851f075c172416387a20a3a049c0930952058a0bfc66302fd0b960e6802082b7198c010812123a5053e17089ee818b) (ReplayFast.packedGroup 6 0xc4c1b48103020a0fec13582a1078a114c47e845908f219f433c881d07760e0c12182451ba2054c06e8713075e2032042cb61027e4fca036c7c90f0e205c5988bbb03b20c4c86d83fb01fa0f4c1e880950b72156c07240438ff604740479069289e0aec0214033a36a4c540428033035203045fc84d109be4c545c1806d272e2114416882f0ffe1fec046876f004e1f9441d406d89a2137c484890b00da094c45880fd0bc61a2c2de8839048a023406b8419082a16b423f8abe8353313426f84fd1212242c7ee88b1035211241f780c104a7137c6a3806d01fa16f401781ff894e4eb4086877f0a8216aa036cfdd253a33746898313066500be99185bd282a1e84139810d005e35bc9d64033810a46d498a806d0066116426881ff035a03e20ffc4d1080609e41e5936f09e6137c74d827307ee01ac417875b108a0c449cb890b11c24aac197403389be13f406089091fba134426f803328a611cc0ff81ad04a603f404685bc83ff0f2c26884f303fe1e9495c8013067900ce48588e112123f741e584d109be2df45ac929d088a03f42dc80330b7a505439080c683ff134427983e308e2100c74d82e305ba09cc1fb8cc482f313ec220406d818201b208ec273289e01aa060c11b242d01b6042806d018206b45c1811d01f216c48f9882500f903e626f8d4b088a1a44422926704ad03065c18d0108b213ec9e6842680db137c8da931509fa24244738fdd170601b467e8cbd0d224a74189825701fa50540d685bd01f205e2036d1b509be4c5427e8455121622c448488e71fba107411980c101fa4a7412c8253155a337433e8443062604a41b3817302d2036403681c4818346d426f931509fa2e0c22a890b116224247ee80c103fe095c33a869105ae104406b80f90b7a16e483d81d523b907fe0608b83035a03e625384a309e616e42de941501f211e4735845707ee20cc05081ff0b5503e625384a309e61134228910307ee03e405040c1a36a137c98a84fd08aa242c45883ef121622c448488e71fba16f4a0a80c119ae10441898691265e05e222ad1b517f105e627988df04e603041fd84b107a64df2060c27302f1021604291b5262a0302224c8e317a5111e7cf8ed0835333a41598cfc818305945c180c1189a065c5fc8d470d16090c4578fdd1a2e0acc6a540c182ca137c27e890912163f74458844304b203f42de941517f21e8412182410d16035c22385b123e606a441284a1094e030441f4447832e0d644228d0f055635020d4c1650b7a2fe4139824101ae16c42d691f300ae04344a493ad211206a2042d1b5010911062138d0087ef1dbc3bf806a810b13cc0b284df262a0fdc253868502ba02149cb8845108220fc3cd8440810b129c34284a309e624244858fdd1162110c12c825701fa06b4a0a85bd0b72110441f8457104a021407285b088832044419806b0a5a029e3bf80a687ef13cc0b284df262a111442293971212242c1fb8fdd1162110c12c825701fa06b490b85bd0b72110413984711cd60bda222c82d105e1be403e43f782ca24244858fdd1162110c12c8cb707ed110e33a869104862fc21fbc4f304b2095c07e81ad282a16f4220827311be05e40d28c6b043603940a34179a6460fdc0bc444189e616f42dc827311be114c228808507a6039404ad1f3012910fe3bf80c6887b0c4c1a38dd9275d10ee484867d20c90fce234900907e5057e26f8bc702be2fc221cccdd1a2632c40f684751b02102221bc4df1a96057e0af91b880a3135c89b8050886b12bc1e79456845b088c316822c848f08e482984f921fe41f4957824686c72124061836288670454010443189aa0c5c80b84f726222e843d1879d018d033e1e584d5102a01ac02180ce885720c41fb831b86364972213cccd19050ab62178c4e83270ab492141838306064c01043339fba0cca211c79b011a043407d82a8884320fc0469054883f34040bb8d4684df09b413788fc882335041f78cfc85270a4c01041898e3a0cea069c18901a5103e6b488428817137423084fc8813137422d83c727fa0fa2203cfc31f8e15fc70a440589aa1d32200c48b040e12220b1c31709de058a1fecb2d16da05dc5ae42df8b4e1c6c2d04015a2261dd40d782a709ae08dc279812705be0052055d0ff0156206a11fc45f047e3f62093c849054e0d64361812687f713cc421928d08ad0fde3fc87fd012d0fd62689295109a145423790ff0eb220540358043068a1bf497241278f22049a1f9c469097213f21f5c8e721b50fa625d84dd09f9097e23493d6847f05b43c440aba0fa1e3498f90ff09f208e43ef87e727a612d419092af04bd0056093879111be02ac024906b047e005419043e7808a121475343e58d1a51121f1c47125710b7e153884905be1dd4417425f9c82097a1f0c6a112ae3f74130c2b31a150426349826081a713e49c5911f20a608e4265851522e2034c08443dd90924f4c15390ff20fa1c7c02142b7879613cc2388e9f0086205415b9068813f1e044108771013e05e60bc8096848f1c7c12343d7863a081a1eac4690a090ece25784a5082900ce18980328263251c09843b1855a222a1d7c94d00210806272944883f312f4344868f09be0804350835f03f20cda1d4c84717090e9e0218894873f079c22e439188f6145a103c4ef2179080625e8207072248b445782012869))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6045937080d3358408c94470392073c2dc80e50b7a076c8ee402786d20db41358068803f007c660801f004e211c67383dd048d009e00f8afb003e009c64684fb0d2604e45df8ff9033a01d4206866d21e6339c1df81ee827313ec344920d116e4b4c458849709b61164474895906fe331c673875d045e02f499880030c86336a00fc01f0272211442390c31a0504e600f824b0272026c5e54139960a1a2425e8fd327d204e464a424b960a137427d8b6304962f2c2068fd51a0632542e393971222241c1139183057a33da125cb050d1212f47e993e9192a092c488401f803e0994474812a848f134415383631092091a132c01f062a099427d804700061a347fc832d09ba097456b432d89f6000c34986470caa409c58c42659ff213ec26e8265064a1a34903800284cb19047fc84dd0d262b5c74b816504ca195440082970c1d099626888f30c8227dc0e9904504ca20cc95b4325a682097482084bb15990c5600f9365062a0a160238284862b13ec3498239077e13e4811831105fb0bf492d4311a0ba0be41ff401f803e009e11c878520260c6c3fd87ff011a009c95480a126490a1611c901305fa418c88f401f803e02ae2688310803f007c7fc926127d2244448384d109ba13ec055825326ca08141a980bd0d1a1904479800303a6099441992b705de3f4c141ccaf0c96329a102cbfb1fa632ea055cff909a213ec11c89f71002065c001937105aa1a34320825d017a2fea00fc0ab003e2114789401f815613ec349840d077e01d4001868d033a43cc33684dd040a1a1c6578d49003e0d1a102d041097632ec0f7c5c71f7906768f881ee80eb10341df91f10d260674102828500ea0d5433984f9050630040748e0a815713440558311908a23ca055d26109f6137417e82530156000c8798e7c815713ec17e82390d0a49849f4890911ce137405542538d121a1c5f740ab847202ac88f9053077e189c31980fd1dfa4aa4129839a85fb134411c933120ba4c8c9d6876f09f2025c49a42e38d0e41ca16cc90704fd0b2e189837e857f211c34484bd06a50af6142800284bb1a2450242538f0e436a125c90707ca053a113c6512895051e8888433028d06160ef8184802f128c4304013802e004c0f941df844e077c20342278aee160c2c28e10830b383c7094015a21e0052083c1f5030901a603483b1020d07761e383f2830b191416c40cb895612bc23c844c810f089c11180b50cd500ce06580870e75001e0038880802b00cc9b280148157212409384d120fa0d8c3c880aa802b005465c415f8ef2057a00ac015006605663bc82be812b0f440c2893c802b00cc4288d0104a6005404a803310920a9c90390ff20fa4b143c880270fbe4caa04ac095006621248e48ce4812b46d41298d311a5e12fc6d592d717f2345c20f83c7012a242c1f440158066214465c8d011a62056400a8b831a2e11a407c8bf882bf212415390ff20fa1c7c15e4117909202a200ac033002a0edc1d54015802a057c2458eff170632e46808bf9022e320a00ac0150065057e01981dd13e6056401983b51a622e0c327815f1a02364482e81a50495057e6728cb91a5e4c54019815f0ef23c0412e80d71882519212ec3e9121604a4680415982b200ca129d3470065092e3f88e84802b212400a414b828e052c05983ba833306648294043871211c41fb8043259d00ce019824b1a61051611b84d701e24f3c82b85ad0d0a41ec16540f989b612ec27e80f9121500ce6a78033197103e611882528067097407c8033028a0ab608c8084828b07d427c814484bb193c07c425382da0f1c04a411782da09ec2238e8681f3030401991b5262a03e408b8c4f00ae4b2c27d81f525f213f448588b112122fe48478252822f4b2c0fa84fb1a5e4c5497c848509fa09746cb8e29121216b48608ed1064a23f408b8c25078e30a208bd2cb262a13ec0fa92f909fa24247ee84851b2a34bc8dc8117010a41745fc80fd05c5045e27d848525f210e467e40f98066045c2688c4f00ae03e40db8d4a822f00cc08b84691a01045e01981f509f6097408b83bb284d097612e82a983ce021408a80e484bb313c21b8d00822f13cc2d891f3022e1dbc1fb807d012e4abc412894920d5057e0af8b92822f16f42dc84f30b62051c0a591f307ee045c17e82e70fd507169d7941b065d06a63718f6e82c311cc1e58043259e22541fb83888087134427b87ff0085051611c811904ba1a140b085b8806700cc156413782a605d4002412991624c2c1208679025100ce0608032823b04743b7877f026e03ec3fd82a8823b4b3c6be80c70ffe1e8c0a2406d8ff204da02cc16b038900ce01991b5262a01b45fc811d00af134404281e70222045407280210b6216b48f980570ede016421180fb1076210c4109208823b137c1198c4d09fa24247ee811d04b219f40d4829905c7137c27e890b116224247ee82590cea107c12141a996d22d642048b60823b03f4042409591de22c4121824107da0fc433c832d064a0c52042c5bd0b72079ca0a855b01ca16c48f9810d01f6176c4a4868480db00cc26f91b5262a41e43e48845272e2424473806d010a1e6c3d0843f0845021626f9079108a4e5c48488e70f921e1c04290db19c9021626f9079108a4e5c48588b11212239c3e48787102e1074308823309f603f404281d919ca) (ReplayFast.packedGroup 6 0x139434686110d26080432481b7237219dc75788bf0ce221b42b0853b016e18847548df300ca4912070c61103da1a4c879866d1d5e06dc06340258c2207b4012812a818f07045b54025836e3a9200cc01f00be134402a8309020a00641e584f3003a0eec23880252662200420982dd07ee113a012c68d0c2243cc03780e10d4225644b188b1122601746038c2d130e2e2a00ec4f309a21844349925b1b224cc489987570642007401281eb07ee3a941e5800108a20bdc30e84711cd63be200cc309003e1a4c02a861103da031c0968b410c92360c7578ea50cda19c41dd85e31002158429d80b7058e3ac47548ead1be61bac00c8dc51d420b7475140c78c2207b434983bf24b63a94998875d1b062cd455e82cb164d017e02a861100be031a095c38516d5041662888471869038659d8b35167a137409a40c78d260efc7d3925a809316dc8158559009216c202ac14d00a903160f1813f03ce14bc08a80e50b5902fe8de80f1051901569b280548133198c09c406f8d121a1c5c740578b8e031202ac309003e015404c805700de31443478233108a41e40238cbb077e0c4c0638d9301c204ac9308d19233204044c280be81c31a3c58882cf17b9031e42291130ede030c1ac406f908a251c4238c3500ae349c34380471626328c08085c705f6092c50b8fef17be035c8b5405580de3534184805500be031c0378d2d09ca1a3c096817f17ea1a240fc84bd037e3a5c28185c11212242c7ee88b111c209647e692a301fa040c08281ad02a6035c01d82030bc605f444b889b058a22141368269038a0382101c1650c8243cc69d80b5045205242d8847f0f0a0eea0bfcd2d09ca1a3c12e8bf48273154405a94550b42045408882bc819b1a243438bec818f007c625806f80ae015202ec4dd2035015600f830900ba000c02383bf00de27dc06384e50d1e011c1df8d9100aa03345898325208a51542a8868526b60cc202ac4e50d1e011c09c934100aa2c4a09cc68f233203147ee86890d0e02c448493ed1759031e77d804715c2171c6198c0f18862e543438fd280df007c184805d00de000c267818f049e035c02389f7018e0334589813915e22c6c42785c10eba2c5495b808d147d04e6272868f008e1a1c0bf904109762bcc2e0813882ff47c4267818f049e03a41478d8901ea190491380a502fe155c11485a508fe080a09cc68f008e410479c84bb01fa515457740cd8d1e46642e38fdd121234cc9f68cba818f27dc267818f049e035c272868f008e285c06380550d0e2c72063c9f709ca2c34343830104ea4fba037c01f0612017400184cf031e093c4fb806f15c2011c2e38c33181e09d481584dd068e16e43c3890901fa0faa037c04713ee31148f884cf031e093c074828f1b1203d461a806f0c82192c61e82670242176c005406f8d4a258c1a88c1080bb000c02383bf00ba0c9c03784e5019a3bec0638bed1636085469240c7818e171c9a040cd80de13943478003008e0efc6c886871df6031c06682f9064a2c42066c6871fc2081409c40c78d260332037c003008e0efc77d806f15c101760018047077e36447d380c70d1e01741048687163634947188cac8413011c59284e50d1e46647f08fdd02722a6c1cd405d8006011c1df8fa7018e3bec347892f1b2208242e38ac7161a01741888235160d082606384e50d26000c0238fa7077e1a1c77d80cd8b8e0be477e9233041219ca063c6930006011c7d38ff7019a40bc06b83bf20423bf433985571df6314402385c715be2b6442792b7264a1d743cd80c6861304c466042898b8e0a2209bc68909be1a3c4ab89591fba22c409b42bd8a7e008209bcfcd04b23f3c09b92a2826304c49da936505790c1e0e093490d710bf6344868717710166261930b01b2090c01d8058857b04c417e82bd19c2191c3218cd5204e336a15ec01f183a04c415e8cce819f033c74d42bd89be3fe434782bd060d0bf600f82fd18390c1e12e8bbe85fb04c467389f700ae0af40238ccf19b62bec64686870b8e12ec47d413182623302144c1c125b904c60a68130823313b442681188263007c09882fd267e0a2217ec289057b0d346674289a21e0a2215bc4bb05f90a2615e830700be0a2415b8b3716561a3c26f825c85fb1a1c87142bda7a2333c5ad82b7983a07e45df428998262d5c66482890d1e0d82144cb57190e33244c38bb482634d94098428586ea140a098c2851a8a0bf41e0801f050a053c15e80470d2604c4140c289058e0c8c9f887850cda3d0476c86e90502232c4bc87670e9e1d4406382b71e861c840f6883307be3caa17ec28527e21a4c023925a857b19245ad4285877e3bec67385c715f506765df920d1919034e4a1920c81571a242e393131349007e055801f029a33c2055c4f9222e034c9da819d003e034c47493f1240e3e840558b131a66171c82980fd061109964ac827e833b034c0cc80d3003e23a40ce905301fa08be5898ca3049634ca069c42f045e034c1fa9053023e13e488f8047098a08e451486a9004645c44268515011a0cfc20c40d381a608ba125c5c727b9046626281190a35091e1488802845f007c14288e9045e0efc34982fc845f447c47483bf047241747f783fe83df19245b841db9a5a191c69041c98c862fba0cecff917bd04e682e8fee8233348c1de408b81b2009a00fc42f003d)) (q (ReplayFast.packedGroup 6 0x98202fc0131fb62c4a026c4db116d004e019801309a2044402f8197128e4cc44008f95082e43bc20c82210d2a12a41e6860f26d6013403b405f802600cc34980351ff2017c822812b0ca9017e01a803300261344088903f06ba4d04570868f0d4225644588b1d15ae26ec57a8b0b00be4c2c271816b02ea049a01ac0331ff200d4019801309a2044406a868f01e611f41d2817f1b12060c08992010b86171c0578d3e830702bc141417f822a04d40bdc1c917e904d6347920d240222bc2e38fdd1a9a0acc68c4115826a32d2089cd89022503ce019803501aa03cc6c48013022a02bc80641158066004c01a80d501e6362410a8113815e0bba079cfa1000608540e440d5806a13440098089207e00cc80e8c1100de2e5c6c480f301b6483461a88b508fa0e94448817b027900d60198ff907f2035434780330026134408881132406094c5ea8ba517be138c2308034822703545d982151945035601980d51b12004c2688111207e01bc08a847d074a044c0bd86a512b222c48f78b9682f7170c2e380af18750456019900b02f6088408a8efc82f73bd408ac36307850356019801309a2044481f81150d1e05ec90180d508fa0e9406689571fba4622066c6a50d42171c06640d5800603545ea8ba508c22f7a0bdc1150066004c268811104a6326c65a84e322a904461e58473022104562688013011240fc019811302f611f41d281151722312406d85c705d905ee00181158d1a04520b3c07702f504e64288d48826b190c657412b9b1202be057807728a9049e19b8005246504569018b96822740fc608411180ba4dda079c4fb022207dc8054013823a004a01ac35b0d420d7c4b184bb1226315c9248ba8802700cc009847308fa116481f800309a23fe401a864101e6044c0cb89472662200411286950c1e182c55f86fb0bb210640f984a9265210d2089c64303923e841558d1081e72e5c3448110806b00cc7fc847d000611cc22c80d5128e4cc434a8801032e178c23e847303ea0f647828efd1d0a37e410c80351d4a054c0be886713221aca06ac68d01e6035405883e081ab1a3426f80d50a0a0d6c48882d917a103ce03786a112c6244c28280f282232e5c5708c35021f4b4c60840f3980e4a3c56f40d5a1ae0aca05dc1c1070501761e582b901a6060a009c033207e03549b29171078613dc26887a72322004c05d838d071e1c9c257831f074d004e27b8223045a112c00992c500ba1e9206ad36500660f2c15c84d101a6060c0d887fb22e20f2c01982b901a6060c9b784ef078636441038167057620548e840d3847a0f5a021c68704fe174c8d9403380860f6400c802507320c5c19a402580861a4c1ec801909ee4c44023803327e243cc6d282d08013010c1ec8019004a053c32480470d2600242888da500674fc4336402589ee4c442668399004a36441864025899a0c5c1cc80f301aa00cc1ab829b01a60082004c04307b2006427b9311099a0c5c01286931f4a4fc43c2811d03ae002478f81ed0cda10c40d18da5072a100473f404380860f649a180188213137c9cb8bb281cf1a34060800281cb2f3402f8c9681c3130c983930a81ab0c7408780e701a9034e08984348087010c1ec80c10031028636186c5087d010e050802507b2006406980e101ca0f0c02181ed03161e9c021880109a200bc2db80770c5e067c2588d7681cb0284268932307b200640a18d9107b212cc00c40e1841a0282069c3d9023a0062050c3d9003240f41ec801901a6028407090f281431a4c06983d9003213dc3d3919101ca134408e8043289e19b441c92c51b4a12d405083730b7d0396069884d0785034e1ec801901a643cc072835481a70f6400c87a70d26034c92d40e58f4e4ada070c35528aa0e0495b40d3a56e19cc77e40c781a60de205bc2a312b101962c08f2080bf130c344824280bb12bc1e7808f071500f6262839080670e6418b84cd247d00961ec903f0031007608a811101ca180c0104019829a0154184801f0032007401284dd006621143088b41024e251c5b590f3060e2dea019c05500324b6c3088849021100965b8801d80320154184801f267e13449b887790fda1ffc40087fb004a3f5400e82530401007600e83ad0065009626893711002009426e803d040246e43438fdd12120d1c657403d89a24dc4400802500ba2444483827f1889009661a82010d0e349a00cc01f00aa006401293f116821a4c308866d21e6038492d8da5079613cc16d403787522dc2012c01900aa1844184801f0d2619247ea93f113de404c14088450fda0074272820123721a2434380b11fba2e74484928a803b01bc1f2895912c622c449c8913003a4a2c5c3908f17fd00765c591e71859006600f805f09a2015430883090032139401283cb09e600741df83bb025a11c401b93311002106c1238d7708260b748f6844f007a01ac139875706ca44ca01bc47109e60f2c308869321e619b46d2913300ca00dc0d690f120fe4dbc20182f505ba113c403806b0d721d643ab937916f100de2388f11058e3abc1f182dd05ce0ba476c8dff1e7e00dc0d48ec080cb11c430881b71d5e43c483f81f105e6100a00ec01d004b139430881ed004a0efc1dd80e1128e211403280b7261a07bc5b58baf272d02de272868d018e095c19b8fdd0d1224245948347165901962f182c7025a) (q (ReplayFast.packedGroup 6 0x304029c30900a61a340428c2280df01bc0588641006a1a4c61a868f0d42256445880e7026e04d416b41378c821a3c35089591162004c3498c8f261604d606b85b9010a4bcc2d640e797be01be320813500de137c347825d09be08cc08986790cee1a1c5d693971212242c7ee88e7127e3f340d680c10b7a16e404282fd0f0e15245f4831308121c441b48e7b17a20f14150880709e6115a037c135007200d40378641023e049492586a10d4a04dc0738c10826f310c61f85c10cc630da073c3ef1162242c172834701ce30ac6558c1c81cf039c60b41358c8204ac26f868f006a0974072413192c6244c9f6412b806a004c61340df92c6244c06f412592b222c41f78c44823f00d45cb411984a6044e25c90e281cb004c5e28ba7056e2e2206fc4b9232d012e5e18afd241a324201ac0350472417411c8035275a1a1414b80130096414c333812502264aa492785b68097447c08c92a901be08e434285d9207e13e40e881cf0b7a039408f882300960b5208cc239275a0a5c089c10d0efe16aa072ce011ad24c0a043c647163101a628c82d30a35014e26e825c806b026c01a805300d249e4693406980d200d40298b1d02322fbc657868d2406055409c8fa080a740fc01a8069163a32bc5f786891fa6336a01ac06900a649e482980fd006a021c474822e810f00d4034905301fa12f481f801f07de22c4485808727d2323412588e919cd021e0438afa806b014c93c803517bd02be40b80dc806b2ecc81f801f00d2014c82980fd15ae03940e988e9006a0ca432086630d4a02f42e18be4806b02bc282890b11622efc01a825b0d4a1e1c95b82ee81cb12e44ac89631162244c089405380d2004c02980e502321a34321827f2406256445883ef192904660cc800281cb06645ef805300d2004c27d80030d1a190c13f8959116203941f792031929039603484fb000609fc4b1891312b222c402980e5003e12e4089d3e90339039603484fb000609fc4b1891301ca141497a80ae81cb01a427d800304fe258c4898013174e4e5c26d92f51781014e0348b2104fe2564458801300a5037623c91da815f116c5ea408d803a013611d86ac802700cc02691bf011a1a2405783d90026007c5cb408d809a200405783d90066065c0098055003e023432086470c1e14ec61e408d81ba0f64057801300aa1a3400f81310d42258c489808d068e30d206ec3d9026a02be1ec80130262013402a803313b6023406e80af0c8e0394089834712123f7415990271a19044e0198611022503961ec801300aa03740578647006601348138ca681bb0f64019804d237e0234998875d10021344009813109ca08cc0cb86790d122f7c5d98313068e12ec21e890911fa09e49b340af87b200cc02691bf011a276c009813109ca178c02a868d0c2207d491986a1066e040c4ab895912c607047ee88b1122604641a38bcd01ca4c2c06e80ae823300cc02691bf13b604645d4408d841a0132043c34715e901360198ff904a60f6400980550c2201340198ff902f60534098868d0d42258c4898087068e2f7a043c04d00663fe45d9404d87b2004c02a8611003e013480e924b12c6244c0988137068e023461a404d87b2004c09884e500aa184401984d102560c4c261808708e601340468fa1068e3a5c485816511c2100c13c81c4811b4ed4019408782560f640098055026200cc0268643276a344469382b31fbe0d1a026c12b09a20f64009813109ca013434480550c2200cc349923324960cdc07e8959035a22c498592d901ae059404380a10b7216b42de8839214e02340a48d7700720eea043c47d010d04ae1ec80330026015430881150262139434693b504ba328a08cc3d90026015409884e50d120cdc0e08c9a80d70b34984404da6ca0f6400980550d1a184400f8131009a40749258963122601ac901834702fd01ae1ec801300aa1a3400f813115b2303c08c8c0709ba0afa026c04d07b2004c02a868d0c2204c4272814d00d60854819825c80d713cc272803308e60f2c3448fa124660cdc07e81ad01421144a0a806a809b0f6400980550d1a184400f81310256407409b804d240605fe0a68ade826f0f6409ac013003e3042095c6890c2213940958137026a2c2a09bc6890c221a4c0e08337026a1952095c4e50c2204547f0833703822baa093c195187901363448c2b009a2b82009c0c10025044e81381da815f096412b806702a605f444b82c514fa070454a4035a41a171c5fd4013806a20040198197002611fc20d927725da0ecc25483cf079a0a4405741118c8e2f9a057c08f00ee4cca02fc6a30d122eca01ecca115da0a2464b403580663fe481f8035182200f401a811d022900f601a8bb30d1e1a24350803d006a0d7410a8caf149e04da01ec035007a328a01ac03500be40fc5cb405fa07e00d402f811d2039017e02f903f006a01bc01980af02c213ec08e80e72406030456e40afa07e136c45b80c115c1017e81f8035007a30d201ad365015e00d45f7868700be04740bd405f8976438a01ec033109a0e8c01e8012806b02bc02f812d006a3f6c5ef405f815e00cc02f83a317bd02be057821501e6030408e903281e7130c34490e2815f1a3c05792010b8e04b401a8fdb1a6502be019805f07461a2434780af0d42035608e8fa0815f255c7ee803300be0e8c08e8d2d02c2) (ReplayFast.packedGroup 6 0x462ed92a50091002e0028001006a004c570800b0b8e170c0088c51024e3112008c4d7046e31442f1877926e216ac3f6852f0dfe0d04001901d0085002e6138ae109ae08dc0058c4503224c8c9d681b303360922005c4bb046e1a1426b935d0bc631440088641203a192c0f385db187a029400540118d4a0e5c4b1845b08ce244c6158c03050a32ac0084027a0ba000a008c76505a10016000824d094a46840c0818d01e2478c8888147024202fa000c00500022dbc0028001000f1e549d48141000d00160028d3300221a240028001006a004c01382990096301c6478c9d0d1e13040468aed007a171c02b803b0d46321c4ac80771162150c8c8824507ee0a1a025c0270022001400080fd0496013400e8b12804f00146518011000a000407e824b1626004c01a8001000a004407e8cf1023630d43478027115e3f7412c84e5199d009e1f78d26802f079c04c401197be001600280170d1e000407e84df04b23f7448493e4800b009c00b8035000a004456c4005804e000401a804b26b6005c9d480048097014c9a18035004e005c002c00515c1009e00b8001004e137c178403b83960252013c0170002046c25e803502560a1448588b107de02346224017800203f408f868f09be09647ee89090211001e3bc88490fa9000601c80011946005c0008007004e1a3c58981551a65009e00080b0802f2f7c000c0270002001c01c8035000a004610a8c10800b085434480db23de22dc96988b51162136c22c889112b231440aa85c7017a1a3409e86410006022411581d91855000601d80270002137c25e86890a06242c45880168003001c0008af300262ba4013803b09be42ac74b85c102ca05dc2de8aef15e21e9c90d92ad10424ac2000c1f5000e009c01d804b09be1a3c25e86890462438c74b850302e605a4484890b0b7a3f7445887a71f9a096495183bf2562019c06c8d93106609bc00080050022186c2048ff4809712f4344801316064fb448590ab21c622c42e08641282a16e42de804b00b2154c0f48afe807700d40038ae0804f001c0098027023e1a3c26f803900762ec45d385c70972140c488890700bd00ee01c868f09764fb49a8890912223f744838fcd007601bc001829928aa0bba037c68f056601bc30d811100022f541fb921a807700e405e803a80df0724066403ba42e2ef2013cad7000f00e40034017855e4a8a003c007002e01bc06294150b7216f43d080f303b5001e0608027002e04b405980b50d1e1a2435089591162004c5208c8f190e0b5c94c84e5007648cc19b8103000d02d6013868f01661a243508959116201bc064930a8167005c5ef4027806a30d400bc01701be32ea00bc027002e01bc05a80df0c82039c07280b3018a3292073c6410c8e50542dc85bd0f4207a465340e58b8206fa06fc06f002e009c05a868927da242c45892a30193035c2d685410b6216f40868699275902d605a80c517e902d6320864717ce02ce05a853b01cd009e00b806f0182047c25e8231025a00d400980850166308c6058295182e4e5c74b83131212242c0b9816911ce04a406c9381004d02ce25e8231006a004c3238c11184e0dd460e8c3d272e41ec48580d70251014e01a8c10802f01bc09681f50026030402982330d1e137c00b80c90cf21a245de89f517622f24189840909764e5c68c890912163f7447e88e11f9a09641e480670206071413e827b07b603fc0c980b308f237ea064c06f0182014c072801789be1a3c11985e301921a2408c84b901be140c35289090b823f747e681ad002e044c5d540178972140c484893f0b820314a0a85bd0b721e8407985490d1219dc33c8bb722062f8c204802f0c3e2f3c40380168233178c064868900260e7448889070d4a50542de85b90b821e840798bc281931a3c0fa8f3906fa1a844ac89631162244c0644053818201bc01a8053172a0dbc12e868d05323122029c0c100a601ba089c0b50a76199c073d4150b7a16e416f81e880a700d402984b90226258c073891327d23012089c035023e492c35285c1027e50542de85b918721e84079c66703d1039e01a896312260d1c60e40538026014c5c440e58226004c5e480f3192503269f6811300ce004c1ce8a3b1f9e4a8c01d815302fa03241a740b1806a30d2037c06f006a02c40428fa0816302c461a8d270d1e1a844ac88b100262f7c1f78cf080df00e403740bb80263252045c45b017501be045806f01ca039c08c80850229046604580e5097a1a249f6890b1162091406b80c1029501663258643097a1a2426f868f04664fb408c89091216243c4898e9706263f7447388b110de17ac0b581750bca3f3412c8067020616f43c3836904d60164164842d054a10a43ee8863103e0b0c3af843d0dc61ef208cc4bd0d12137c34793ed1212242c74b8fdd116205ac0ba8fcd04b209140028a6f28aa29c2073c4bd0d12137c347835b066e1a8422c81ad12b222c48e1824281cb022c072808502f5039601a811901c9022e01c812d006a039c09284b9018204d411885bd0f0e04dc6048c15068e0c4c26e890912163a5c473812902e605a404541378c8604da09acb8f0c86192c09a412580263084321864b1846515460f40e7806a039c060811f024a492c3528137188630fc2e09455186d04de0bb8e97010a0a5209acb8d28aa2e42073c01301ca)))) (q (q (ReplayFast.packedGroup 6 0x5340218007108a00dc05284d1004a171c959830900aa27bc0808cbb077e111468c80891a650096003809f029a00dc02180a5004a21144f7806b108e00c403e818f0492035c50b92b3061100c604f814d1976211402180a5128e352401b8085006101ae04f814d008602942688845105a1fec417875d014227bc4a38007006e009434780a9014e01f40c7824901ae285c184811d02c2023c0018fa10fa6201c0358d0a8153053465140a7818e0b2c06a8cce814b340c4238cf0813f003c422903d26ca010c184809f287222f445880a5241a10345e5409fa6ca027a052c0431929027e0218007160902360218845263e007a014c45b005102163468643018d01ae27181c126aa398a021d2b304aa053401b884500863c4c03e806b108e1c1c0558ca280d721144f78255029a21140218f1300fa41f43c380371976483445788e719ce34cc18984dd12fd010e422903d108a053403591e922261be411b83d9000e010c12a814d00d6041401b8085108e171c6678beb142d02160a6825500d6135c08288451a6600fc2228d1880d7211481e8255029a01f43448007020a00dc422806b0006053c83c83bf1b26021442385c7199e3ed46514085846634cc68c8ce7081232ea03ecbfb108e2f7a035c84513de00dc03e8847194601ac667407d806e339c0358cba806f001c09d402989724242003c14d000d005e15493a8800f01f40038017108e353401b80291a0500de00b8007108e21144f78cbb00fa353483c8d1908b646d45fd808501f200da042c017108e001c422807d1a9a41e468c845b13de32ec25d84db240e0414060808519ce03f41f4831306662422014c11d00a9005e00b807d108a00a2018d2b300a900a60468cf0802f211403e80071a5a41e48da8031020a005c01b868f1a162f7c0e19076802f001c01881050d1e46d403e8d2d1a662f7c14c80171a4e00a4690403187b2211403e8d2d21fe204c04f80a910523b8401885aa813f1dfc3b780fa811b40f402a407da56601f2014c5c1005101f60a68845236a01f404f884717be1a2400c80070d1a00dc66781ef19e202344f793db2696342c65187b9020a0c4c07090ff01ae0fdc2d8409f80fa001c8da809f17f61a2400c803719ce340c26e81fa80fb02c44238007236a21145fd80b51a3213cc03e883f014a201c68180b7014e352205bc6890d1a190c2e983ef02ee22bc45988b1127e24ec4ac861f0be21a7c2a4852f0ac634fc51c93ca816b001c0588847085e31448da8bfb097a339c42282b3117a3f7445889091f9e102c0b28c85016a35244a3803f1a0502d615988bf10da07046bd90031a06201c268847f084220ea059c6430be502c604f8007236a21146678bdf085e041405884e51a1613cc03e883f014a201c67880a70d1a18446938fa10ba60fbc4578fdd127e096430f80fd035502c68da8bdf0d121a34308884509c20acc45e8fdd1162255c058894719e20b5c06b907b03b634842e0869e8163070430888451a4e3e846bd86b919e2201c41d879b0f420d62052c473079613441a287ff26fd027e0038d32812b0ff404a8342813300cc5b186930cda43cc0d28b7b02ee3a2a04ac16d02e22f5a046c1b9047d02261598fdd1212230447588c30382137c18983e9070e0d9c33f8dcf084a1a743114087942a2e5c4f28bde80ff006400f8b3880ef13cc23980ce80df1354222809f09aa10aa02ec47300b9001e003803880d33c7c08340678476058a02fc309197900260fa800880330f6400c405587b2015202cc23903f9014e42383528097443c00040498c82077a01ac4c1006901060e6822a807b2134034403b81d2056a01ac68702ee004634780b70d4100060a68000801709dc16040058c863522000c001081a00d4008800b000a000426b8669039a2c4c13a8d330b8e1a94320900d0c7a09cc95b403580220014001827f0016000401a8b13007634947d093e6802300140008237006a00f402086850f2a4d840084041807a255c49f8fdd00160014000823700061a34020868500721e542db85d101fa152403f825909b24d34403924f0c3e06547d0403d807a012400580010082255c7ee868f233219a413a804b1956333a025c68f12ae3f746678d0b0f4e138c8bc85be809300f4002800b00020104699800312ae3f74346919912ba22442e38ccf0f4e40bc71785bc808300d40058c34807b002c0028b12801700040058005006a00ea005c00b000200d4020804b18221a3c05d84b926a2137c8cb89091fba3f3412c81ad01fa00f432080490229012e4ab89631fba244c608868f09be50e412c80fd232e12e490b830880870d0400140418016001457a400b800a000401a800b00770644021400b80161a3c26f803b27da24247ee825901fa3f340d68911120e12ec9a88005000200f432080410006012626b82750c7a09cc2df40418c86485c66d403d817a507c01c921719b100ee00082370076417401d800b000a000400981310006064401e8641010e4fb45828041255a0294485803f04921fb447088ef1616035c07a81d50452116423c914504f62b9a01ec03d0d49010e11b93ad09ae09240d99323033500f60c88b0509ae056459285c1007e2c6458592ad24362084222403b80160014098803b007a411426f868f27da24247ee917928a900f6347941f163900ee001827f1639) (ReplayFast.packedGroup 6 0x13b4428803c802f00048d58d30802700046984011802e002611c80ef16de098c03a4007877e3a12002c23700f900060008849267500060028001000e004c27b93110066002418b87852026075c05084310ff6023c1ca84f702cd0026266847301a601741e5840305720a4a000c00501820024002801f0032001c0088001179608540124001800e00040088acf158207e481f8ada8033001400f800900222c1400c904d184d006600880070031007e0088d03000a002400880310b8e007c012d03f184d007e34784df205e035c65b93de803b08dc8c886850366456a00cc215179500260a6801119e100160088007000a012c00c801f184e001c0128009000a012c00c800703f2012c0088145179500260038005009600640088b62800b004400f801d0012309c347801d0012001c012801106120014013935109763252013c01d00220024582401d800e004400e807f0002053c34680470612009426e801f004e4fc47ea901d04ba2e5a013c011003a007c613401d80220c2401280050d1e001c0098001169e38c4560400580220c2400286890d0e00d4344814f0d1e001c00e93f12682072401380cc806b053c0038b0528723f744ab944d19ee33ec0488bca800b1e140a7804700220c2401284dd000e00d4681801927e200147f08337035a2c2418d8076806b404c3c2814f008e1a3c26e8011000e015c582801d01424fc43fd903306fa09740e08ad10636025a018c01116090096008814d000e0094025801919e1009e45d9438804b004400f814d186a0094344801106120534013800700ae34ca013c14d162500960a68bdf00220534678801d800e3f540094011804a0074012842f004e094c00884b9004a001c01880c106ea0ee45cb834b21c500460138025000e00c40fa814d17be130450a816d1a5a004400e8fee80231a240a6800700220ab461a4027a36a00960038031029a009c012803508d200dc021804500a6057c5fd8cbb0d124b4a029c031004e00940a68035006e11a400380530006141448588b10bbe2fec3bc811680a7001c0434045964a057c0224043806e009c0038031029e003c50a8bfa806f00c40a68027004a00d42348007006e000c02183970ca2141448588b10bbe01ec5f34043800e2b5c9a0805a806f11a40038649142a0e5c56b4035800e2f7c5898a150bbe34b44588959044e01ec6904025829a1a4c01881f5004e0f6400381a504a600d42348025008605c43268e8f011a01144248037072e2fea022c00715c207e456b4025806200d423484b9004e001c0a78025142a4f845cb403587b2009c01881f5034a05340038bdf162602547f7852b1d1e171c4248d32804f001c018814d046e10340228035004e014c0998c50804f00d40998031006a01142348237029a01541cb8649004d01560038031006a0534022823715c2014e4f28026808b00c401a813309ae001c991814d1626103469985c7186a40bc06b8a17199e011411386a51a4239e403681e0808b05344ab8fdd14be050c685403587b200c40fa84d7046e02142834031800e00c40258035003a2dea01ac0070062012c01a8b33221e2d540a68b7107de22c4485834701822d6a01ad1b50063001c0188045006a057c029800116aa2b2c59980ab1709014e018804d008b00c41ec814d000e00d41298063004a00045aa8acb16664b4c88f806703ca0112012c14f2026003c3f680251a922fec00285f2804b053c02a868d0972094c1ec800700a6171c26e84db0d4625644b188b11226141422c8467004a0fbc66d8d1118f60e5402c406781322cca02ac007163a01540a84025977e2f540128ba480c7001c5b88bdf1a4e00041f7814f00ab22c41324035842e00c6003803100c600d402a800709aa003c80993230ff2019c5fd8b25042a3142033c14f0d1a12e4003806700d61a245cb808b00de2f52035c5c70972001c02986a311f6136c1ba89631856023c48986d50a0a119c601406780ce053a01ac063006205340038b7117be2c4c61a80010d121a3c0a7800f1a66171c01a86a280c700c4003806309723f540008b4115961a3c9a881b316b5019e34684b9000e2b84045806f1615018e0a6800716e206f4000403592ae3f74159806f1a1500c60a6800700c600d4018804700ab00045a08acb042a2cca018c14d00c600d425c8253000e000c3468055166600c4000800f17f5015600380990002404c3f680b3163a08546224035800e2dc402a803480c70f640a68007081a019c25c8063029e00045a08acb16f62e1434784df0b8e0b8a031c0070d1a01ac5c28b2518a200049a8806319cd01ae00380710b8e01ac5654071800e3f540008b4116f61a1c47d4067881a05340038b13186a349c0448d330b8e1a1c031830280632e5c0188ad6806b001c5ef8c351a4e3e8401a4059862e1d4c26a84f90472414c033906b0246027a026d0130ff2135499184f9009a0ad402c810d00e2020404185be813f061c41880ed038d02367438e8b260a121200ec04d011a00740ff85bc810b021422e408d809a00740174025880a0092044c237000e000422e91a3010b0574342407da0ba0032035cfd5000101560238000808732bc5f792d3163900de00381f9021d00c626f8052804b1b5415880e2800f0094003814d00860414959801e804b4d940218007011a309a003c09f0466)) (q (ReplayFast.packedGroup 6 0x11a000c0012566000481f80150002010400980350042426c4848fdd1956000c9738062800300849a380410002004c90880390a0a24344558063002a006488f81ad007200ac730825f01b601a4026c04d006d01260b6802a8003004c01c80a9004a01040008501121622c400a8019009e0124046807300220fbc04b806f0105012600a8019008200ac0b68fd9009219d49a8809100de0142027c015003222c4047807b07de0044622806f00b901160298684801f00b40b68039007a2134009800f008a082c01b400b8016021422f806c809701ec1598086808f13746f0400d89f60032007c46301f1002e005800e8073211401680a68057006c0134029807a018c22f8026801f01ac22d8072801300240078062804b009403684bd00a9009625c84c100ad003e053812d00962144023804b014e04b442489ef16de00e2004c0a7005200940258009035e004c0fa804b0036013c234800f00561fb424287cf1de9003e097804a8013005401480250096006c0078059001201ea02cc04b00b2017c03e808900c2036c03c8e610136211498f405f8096005402f800900fd017e025805908d203e401b40598036021402c805700da12fc06d816d048222cc47882130fda4caa027c12f003601ea021c007006900ae02e807700fa027425d91a3003605940ee807a8053214402540258096214400a8025007a012c0da81f5268600ac014808a80570a9c128801b07ce07b48739345018612840154029812a00cc0148074804b21240254011846212e406d81288017118c2348086800f085c05380a9240e08e4021805500ca004482e802d034a028c42280252422015c04484b90016082c0034025804a010e02180a900be481c11c80f701d6417414f804f034a024a02fd1090087029c02180db006d010e01b80430152481c05387a9005a211411c905d034a017c0a68013000e39840b7807080bf481c0314007814e04b481f80068087481c021801100cd010e26180a7015200440168d03108a05b412088b112160f54021405180be01441f78080813f242c458802707de007a03cc4bd0539014e2ea85dd034d010e02588571a6500a60da80290876042a01dc84d005900960ab8040804302ac031401d8156018c0198025013e004c0508021003a010401884bd00864fa448488490075010e012899d013d00ee04f9079000600940098019014200740188fdd26123fcc01a4025813e009401d8021008100ee0fb801b0006005c02940258026027c25e80ad00f2205c01980030026027c00c80a1006a00b426f8691004a00c401d89091fba4a7412b80fd035a010a03cd191006602b40098001097a027c22c8019006200b442285031212242c7ee88e7116200d408080791aea397c1df878520264a7412c80030cea0d0495186ff050d01e627988430f0e16d41b582a11bfa114c03c81d5219d02b67f9809f8066027a055c01308d2009c054c01b014f005400c40a5813a027c280400180024332051c0010fe102860008178802b000400a402d800200b204fc0011b55006e000801a813b000496b409b80024b2a04cc001167d025e0008b52812b000457c40918002322a047c001183102360008b5881170004587408980022f4a043c00119d102160008d08810700045bb40818002335a03fc001172501f60008c2880f700046124077800230c203ac001160101ce0008b6080e3000467c406d800233ba035c00116d1019e0008b8080cb0004598406380022e0a030c001193101760008c0c80b3000464f405780022f6a02ac001178d014e0008ad480a300045dd404b8002353a024c4c31479011e7fc800c808300045fc403b800200b44228502801b005c00686610043008401d8017001a468c3bb821d041e018c13880410f96016451f404184e2015c02e403b80421ddc01d804123d2483c9ea833a808300ec0108271205e005c0068b47008228fc3e58783240e3a248154041804200ec3bb82711042487c039403b802e003433191a30eee0084138803b0082084419c80608083005c0068663008100ee3318ee1100a03ec1754021a346008410d821f0eee00ec04e8001009234f2010c017001a00843bb91e922261be440285db2475008600091a3008e083c10e8777007602740c0921f1faa40bc26b8017001a08dc424805301460084068868500ca01446d5801900aa012a032c4f7015e0a2a028c3bf1de9011e01d91a303023f5402884d7046e2124029830b008e0efc1b8837705620dec207403b802e003433191a30076086c68e403b802e00348d18181243e00ec817405380a64bf2031c27123d2005c00682370681017619d878305fd01260c2804900ca101c2bd8fc480b700040dd4059900a176c3ef863a80af02e41954055800202bc1df83190b8a353a029c0010881012e0008d3c808f0c140c4830e808b12e4005404389de0ac406e80cb10660e4a01ec0011a2d00de0008cb8803b1e5c27b83a1056211e40d08dfd0716205418e80ad134d005e00b8611003a468a01ac001189d005e8d58017004e00ce000801b1645009e0008d00802f026c013800119ca005c013d0df004d005e01380170032000462784d709721a449909350804f009c8d5803180023392013d1ab0002005c62784b90d220064012c001005a21149a8401f8002351a00cc0011645005e00b8fd50992) (q (ReplayFast.packedGroup 4 0x10427d801d0a0a242c458903f07de00c400f80110099000e05484fb000204b400280030131001627d812d005a00e400384b9000a0b8467180fd0016005c007400b89f602a400c800e800b13ec00284fb025a02a4001400789f604b4054800100e6000e006800e80030d24096800104a2001c01040018692004c00d83490016001c00080152346001c1a4801b03ea000c71b4021a346003a005c1f5001611a400a807a800f001c000c349003604b402d800105c200e401a801313ca009a003d11f000200540fa8a291c82008c82940018002010a002c12d000e0014007400183ea0084002931700010016308812d000a006c1cf4021803609440fa812d00b600a4426812d003612140078d952346487c0224019a346135c11b868502ba00bc22e400f8032006c012800100b600e400782e1002602944848fdd004200d2007c0190002006c01280410072009c00980a5121622c41f7801f0532003c03140218036012c01f803c802b053410b800080131ea49a38008800701240204001802a004c0208019006600740108001097a009c01884dd09fa242c008806f006d0006000802113be000c0208013097a40f43d392f5108a00d49968ce28043007401980130082008481e8845013e1412010c01d006601040098027003e12f41f780311162) (ReplayFast.packedGroup 0 0x11ab014e002401d80130002018c0548027000600e4054812d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33673 : (runProg 6 (evenMask 217) (s33673,get4 s33673 0) p33673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2991 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z575,Z4198,Z575,Z575⟩,⟨Z1344,Z5203,Z1344,Z1344⟩,⟨Z2177,(R (R Z6787 u16 16) u80 80),Z2177,Z2177⟩⟩,⟨⟨(R u65 Z128 65),Z3372,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z905,Z4471,Z905,Z905⟩,⟨Z1456,(R (R Z5405 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u45 Z2312 45),Z7174,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z308,Z3593,Z308,Z308⟩,⟨Z1034,Z4833,Z1034,Z1034⟩,⟨(R Z1629 u16 16),(R (R Z5644 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2557 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z3821,Z486,Z486⟩,⟨Z1184,Z5047,Z1184,Z1184⟩,⟨Z1834,Z6251,Z1834,Z1834⟩,⟨(R u126 Z2778 126),Z7513,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3195 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z611,(R (R Z4242 u60 60) u124 124),Z611,Z611⟩,⟨Z1365,Z5240,Z1365,Z1365⟩,⟨Z2211,Z6918,Z2211,Z2211⟩⟩,⟨⟨Z172,Z3422,Z172,Z172⟩,⟨Z936,(R (R Z4543 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1484 93),Z5460,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2458 u16 16),(R (R Z7293 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z342 103),Z3641,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1091,(R (R Z4891 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5714 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨Z1234,Z5083,Z1234,Z1234⟩,⟨(R Z1866 u104 104),(R (R Z6315 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7536,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z692 u16 16),Z4325,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1396,Z5293,Z1396,Z1396⟩,⟨Z2242,Z6949,Z2242,Z2242⟩⟩,⟨⟨Z191,Z3464,Z191,Z191⟩,⟨Z985,Z4738,Z985,Z985⟩,⟨(R u29 Z1506 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z7314,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z382,Z3718,Z382,Z382⟩,⟨Z1131,(R (R Z4934 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u102 Z1755 102),Z5838,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2673,(R (R Z7469 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,⟨Z1252,Z5115,Z1252,Z1252⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,⟨Z2867,(R Z7672 u24 24),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4402,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1418,Z5353,Z1418,Z1418⟩,⟨Z2275,(R (R Z7071 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R Z270 u38 38),Z3528,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1018,(R (R Z4781 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u29 Z1564 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1161,Z4986,Z1161,Z1161⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z7489 u24 24),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z555,Z4138,Z555,Z555⟩,⟨Z1316,Z5150,Z1316,Z1316⟩,⟨Z2133,Z6574,Z2133,Z2133⟩,(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3020 u60 60) u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z585,Z4210,Z585,Z585⟩,⟨Z1349,Z5215,Z1349,Z1349⟩,⟨(R Z2184 u110 110),(R Z6818 u24 24),(R Z2184 u110 110),(R Z2184 u110 110)⟩⟩,⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z920,Z4498,Z920,Z920⟩,⟨(R Z1464 u124 124),Z5425,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2333 45),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3614,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1038,Z4845,Z1038,Z1038⟩,⟨Z1637,Z5658,Z1637,Z1637⟩,⟨(R u49 Z2578 49),(R (R (R Z7433 u16 16) u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z492,Z3830,Z492,Z492⟩,⟨Z1195,Z5060,Z1195,Z1195⟩,⟨Z1838,(R (R Z6295 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2808 u39 39) u63 63),Z7519,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z615,Z4260,Z615,Z615⟩,⟨Z1374,Z5253,Z1374,Z1374⟩,⟨Z2223,(R (R Z6935 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z178,Z3430,Z178,Z178⟩,⟨Z958,Z4659,Z958,Z958⟩,⟨(R u93 Z1489 93),Z5488,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2483 u80 80) u104 104) u110 110) u111 111),(R (R Z7297 u16 16) u80 80),(R (R (R (R Z2483 u80 80) u104 104) u110 110) u111 111),(R (R (R (R Z2483 u80 80) u104 104) u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z346 103),Z3647,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1112,Z4906,Z1112,Z1112⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5738,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z3982,Z510,Z510⟩,⟨Z1238,Z5090,Z1238,Z1238⟩,⟨(R u102 Z1969 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2840,Z7550,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u126 Z3292 126) 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4343,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨Z2249,Z6954,Z2249,Z2249⟩⟩,⟨⟨(R u1 Z195 1),Z3489,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z991,Z4745,Z991,Z991⟩,⟨(R u93 Z1529 93),Z5535,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z7318,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3729,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1135,Z4947,Z1135,Z1135⟩,⟨Z1765,(R (R Z5847 u60 60) u124 124),Z1765,Z1765⟩,⟨(R Z2678 u124 124),(R (R Z7473 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z539,Z4070,Z539,Z539⟩,⟨(R u29 Z1260 29),Z5123,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6378,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,Z2875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3327,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4411 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1425,Z5366,Z1425,Z1425⟩,⟨Z2286,(R (R Z7081 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u102 Z282 102),Z3538,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1022,Z4800,Z1022,Z1022⟩,⟨(R u93 Z1581 93),Z5593,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z465,Z3774,Z465,Z465⟩,⟨(R Z1170 u24 24),Z4997,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨(R (R Z2760 u38 38) u62 62),Z7494,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,⟨Z1325,Z5172,Z1325,Z1325⟩,⟨Z2151,Z6651,Z2151,Z2151⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3038 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z594,Z4215,Z594,Z594⟩,⟨Z1354,(R (R Z5219 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2189,Z6842,Z2189,Z2189⟩⟩,⟨⟨Z159,Z3395,Z159,Z159⟩,⟨Z924,Z4526,Z924,Z924⟩,⟨(R u29 Z1470 29),Z5433,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z7202,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3618,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1042,Z4855,Z1042,Z1042⟩,⟨Z1645,(R (R Z5690 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2589 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z498,Z3848,Z498,Z498⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z1852,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1852,Z1852⟩,⟨(R u127 Z2818 127),Z7525,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R (R Z3209 u110 110) u125 125) 126),Z35,Z35⟩,⟨(R u45 (R u29 Z628 29) 45),Z4275,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨Z2230,(R (R Z6939 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z183,Z3452,Z183,Z183⟩,⟨Z967,(R (R Z4698 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1494 93),Z5494,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z357,Z3690,Z357,Z357⟩,⟨(R Z1117 u24 24),Z4916,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1733 u38 38),(R (R Z5744 u60 60) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2651,(R (R Z7460 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z515,Z4007,Z515,Z515⟩,⟨Z1243,Z5098,Z1243,Z1243⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z6335 u16 16) u80 80),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2845,(R Z7633 u24 24),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3299 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z724,(R (R Z4358 u60 60) u124 124),Z724,Z724⟩,⟨Z1409,(R (R Z5307 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2260,(R Z6975 u24 24),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z226 65),Z3496,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z998,Z4756,Z998,Z998⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5545,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2514 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z406,Z3737,Z406,Z406⟩,⟨Z1142,Z4959,Z1142,Z1142⟩,⟨(R u103 Z1796 103),(R (R Z5895 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z544,Z4102,Z544,Z544⟩,⟨(R u93 Z1292 93),Z5131,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R Z6487 u24 24),Z2083,Z2083⟩,Z2884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3337,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4445,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1441,Z5376,Z1441,Z1441⟩,⟨(R Z2293 u124 124),Z7085,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z3566,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1026,Z4806,Z1026,Z1026⟩,⟨(R u93 Z1591 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3797,Z475,Z475⟩,⟨Z1175,(R (R Z5009 u60 60) u124 124),Z1175,Z1175⟩,⟨Z1826,Z6062,Z1826,Z1826⟩,⟨(R u126 Z2769 126),(R Z7505 u24 24),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z563,Z4171,Z563,Z563⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨Z2158,(R (R Z6749 u16 16) u80 80),Z2158,Z2158⟩,(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3045,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z601,Z4235,Z601,Z601⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2198,(R (R Z6886 u16 16) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z164,Z3413,Z164,Z164⟩,⟨Z931,Z4535,Z931,Z931⟩,⟨(R u29 Z1475 29),Z5449,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2447,Z7206,Z2447,Z2447⟩⟩,⟨⟨(R u103 Z335 103),Z3633,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1076 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),(R (R Z5702 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3856,Z502,Z502⟩,⟨Z1230,Z5077,Z1230,Z1230⟩,⟨Z1859,(R (R Z6309 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u103 Z2823 103),Z7530,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3255 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1391,Z5271,Z1391,Z1391⟩,⟨(R Z2237 u111 111),(R (R Z6944 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z187,Z3458,Z187,Z187⟩,⟨Z979,(R (R Z4711 u60 60) u124 124),Z979,Z979⟩,⟨(R u29 Z1501 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z7309,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3708,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1122,Z4924,Z1122,Z1122⟩,⟨(R Z1737 u38 38),Z5775,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2660,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,⟨Z1248,Z5108,Z1248,Z1248⟩,⟨(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R (R Z6343 u16 16) u80 80),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111)⟩,⟨Z2854,(R Z7639 u24 24),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z748 u16 16),Z4379,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨(R Z2268 u60 60),(R Z7056 u24 24),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z255,Z3503,Z255,Z255⟩,⟨Z1005,Z4769,Z1005,Z1005⟩,⟨Z1553,Z5568,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1146,Z4974,Z1146,Z1146⟩,⟨(R u103 Z1808 103),(R (R Z5971 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6542,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z883,(R (R Z4458 u60 60) u124 124),Z883,Z883⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R Z7107 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u102 Z293 102),Z3581,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1030,Z4821,Z1030,Z1030⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5633,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2553 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z481,Z3813,Z481,Z481⟩,⟨Z1180,Z5038,Z1180,Z1180⟩,⟨Z1830,Z6146,Z1830,Z1830⟩,⟨(R u126 (R u102 Z2774 102) 126),(R Z7509 u24 24),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨Z568,(R (R Z4178 u60 60) u124 124),Z568,Z568⟩,⟨Z1337,(R (R Z5184 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2170,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2170,Z2170⟩,(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2992,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z579,Z4202,Z579,Z579⟩,⟨Z1345,(R (R Z5205 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2178,(R (R Z6789 u16 16) u80 80),Z2178,Z2178⟩⟩,⟨⟨(R u65 Z129 65),Z3373,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z906,Z4487,Z906,Z906⟩,⟨(R Z1461 u124 124),(R (R Z5409 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z314,Z3594,Z314,Z314⟩,⟨Z1035,Z4834,Z1035,Z1035⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5647 u60 60) u124 124),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u113 Z2558 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3823,Z488,Z488⟩,⟨Z1186,(R (R Z5048 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1835,Z6270,Z1835,Z1835⟩,⟨(R u102 Z2779 102),Z7515,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3197 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z612 u80 80),(R (R Z4243 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2212,(R (R Z6932 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z175,Z3424,Z175,Z175⟩,⟨Z941,Z4567,Z941,Z941⟩,⟨(R u93 Z1485 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2459 u16 16),(R (R Z7294 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z343,Z3642,Z343,Z343⟩,⟨Z1095,(R (R Z4895 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z3875,Z507,Z507⟩,⟨Z1235,Z5084,Z1235,Z1235⟩,⟨(R Z1867 u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2831 127),Z7538,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z694 u16 16),Z4326,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1401,Z5294,Z1401,Z1401⟩,⟨Z2243,Z6950,Z2243,Z2243⟩⟩,⟨⟨Z192,Z3465,Z192,Z192⟩,⟨Z986,Z4739,Z986,Z986⟩,⟨(R u29 Z1508 29),Z5526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z7315,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z385,Z3719,Z385,Z385⟩,⟨Z1132,Z4940,Z1132,Z1132⟩,⟨(R u102 Z1756 102),(R (R Z5840 u60 60) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2675 u124 124),(R (R Z7470 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z533,Z4054,Z533,Z533⟩,⟨Z1253,Z5117,Z1253,Z1253⟩,⟨Z2048,Z6358,Z2048,Z2048⟩,⟨Z2870,(R Z7742 u104 104),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4404,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1419,Z5357,Z1419,Z1419⟩,⟨Z2277,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2277,Z2277⟩⟩,⟨⟨Z275,Z3531,Z275,Z275⟩,⟨Z1019,Z4787,Z1019,Z1019⟩,⟨(R u29 Z1565 29),Z5577,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z455,Z3764,Z455,Z455⟩,⟨Z1166,(R (R Z4988 u60 60) u124 124),Z1166,Z1166⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨(R Z2757 u38 38),Z7490,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z556,Z4139,Z556,Z556⟩,⟨Z1321,Z5151,Z1321,Z1321⟩,⟨Z2136,Z6578,Z2136,Z2136⟩,(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3021 u60 60) u63 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z587 u16 16),Z4211,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1350,Z5216,Z1350,Z1350⟩,⟨(R Z2185 u110 110),(R Z6822 u24 24),(R Z2185 u110 110),(R Z2185 u110 110)⟩⟩,⟨⟨Z147,Z3384,Z147,Z147⟩,⟨Z921,(R (R Z4502 u60 60) u124 124),Z921,Z921⟩,⟨(R Z1465 u124 124),Z5426,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3615,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1039,(R (R Z4846 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1639,(R (R Z5660 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z3841,Z495,Z495⟩,⟨Z1196,Z5062,Z1196,Z1196⟩,⟨Z1846,(R (R Z6298 u16 16) u80 80),Z1846,Z1846⟩,⟨(R Z2810 u39 39),Z7520,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3206 u125 125) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z616 u80 80),Z4262,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1375,(R (R Z5255 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2224,(R (R Z6936 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z180,Z3434,Z180,Z180⟩,⟨Z959,(R (R Z4663 u60 60) u124 124),Z959,Z959⟩,⟨(R u93 Z1490 93),Z5489,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111),(R (R Z7298 u16 16) u80 80),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u111 111)⟩⟩,⟨⟨Z347,Z3649,Z347,Z347⟩,⟨Z1113,Z4907,Z1113,Z1113⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5739,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z7454 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z511,Z3983,Z511,Z511⟩,⟨Z1239,Z5092,Z1239,Z1239⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z6330 u16 16) u80 80),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨Z2841,Z7555,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4350,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1406,(R (R Z5300 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2253,Z6955,Z2253,Z2253⟩⟩,⟨⟨(R u1 Z200 1),Z3491,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z992,(R (R Z4748 u60 60) u124 124),Z992,Z992⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5536,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2511 113),Z7319,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3732,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1137,Z4948,Z1137,Z1137⟩,⟨(R Z1787 u39 39),(R (R Z5854 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2679 u124 124),(R (R Z7475 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,⟨(R u93 Z1281 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6406,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,Z2877⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1430,Z5368,Z1430,Z1430⟩,⟨(R Z2289 u124 124),Z7082,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u102 Z283 102),Z3540,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨(R u93 Z1582 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3793,Z466,Z466⟩,⟨(R Z1171 u24 24),(R (R Z4999 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1823,(R (R Z6042 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u126 Z2762 126),(R Z7501 u24 24),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z560,Z4147,Z560,Z560⟩,⟨Z1327,Z5173,Z1327,Z1327⟩,⟨Z2152,Z6666,Z2152,Z2152⟩,(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3042 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z595,Z4227,Z595,Z595⟩,⟨Z1355,Z5224,Z1355,Z1355⟩,⟨Z2191,(R Z6856 u104 104),Z2191,Z2191⟩⟩,⟨⟨Z160,Z3399,Z160,Z160⟩,⟨Z926,Z4527,Z926,Z926⟩,⟨(R u29 Z1471 29),Z5439,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,(R Z7203 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z332,Z3619,Z332,Z332⟩,⟨(R u29 Z1044 29),(R (R Z4856 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1650,Z5693,Z1650,Z1650⟩,⟨(R u49 Z2590 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z3852,Z499,Z499⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z1853,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1853,Z1853⟩,⟨(R u103 Z2819 103),Z7526,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3242 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4301 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1383,Z5264,Z1383,Z1383⟩,⟨Z2231,(R (R Z6940 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z184,Z3454,Z184,Z184⟩,⟨Z969,(R (R Z4699 u60 60) u124 124),Z969,Z969⟩,⟨(R u93 Z1496 93),Z5495,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z360,Z3691,Z360,Z360⟩,⟨(R Z1118 u24 24),(R (R Z4918 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1734 u38 38),(R (R Z5747 u60 60) u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2652 u60 60),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,⟨Z1244,(R (R Z5099 u60 60) u124 124),Z1244,Z1244⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z6338 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2846,(R (R Z7635 u24 24) u104 104),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3304 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z745 u16 16),(R (R Z4359 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1410,Z5322,Z1410,Z1410⟩,⟨(R Z2263 u60 60),Z7039,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z999,Z4761,Z999,Z999⟩,⟨(R u93 Z1534 93),Z5546,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1143,Z4961,Z1143,Z1143⟩,⟨(R u103 Z1797 103),Z5962,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2688 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z545,(R (R Z4110 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1293 93),Z5133,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6510,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2889 u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1442,Z5378,Z1442,Z1442⟩,⟨(R Z2294 u124 124),Z7086,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u102 Z289 102),Z3572,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1027,Z4809,Z1027,Z1027⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5610,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2550 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z476,Z3799,Z476,Z476⟩,⟨Z1177,Z5014,Z1177,Z1177⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u102 Z2770 102),(R Z7506 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z564,Z4172,Z564,Z564⟩,⟨Z1333,Z5179,Z1333,Z1333⟩,⟨Z2159,(R (R Z6764 u16 16) u80 80),Z2159,Z2159⟩,(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3049 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z605,Z4236,Z605,Z605⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2199,(R (R Z6902 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z165,Z3415,Z165,Z165⟩,⟨Z932,Z4536,Z932,Z932⟩,⟨(R u29 Z1476 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2449,Z7208,Z2449,Z2449⟩⟩,⟨⟨(R u103 Z336 103),Z3635,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1077 93),Z4885,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),Z5711,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,Z3857,Z503,Z503⟩,⟨Z1231,Z5078,Z1231,Z1231⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7532,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4317,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1392,Z5273,Z1392,Z1392⟩,⟨(R Z2238 u111 111),(R (R Z6945 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z188,Z3460,Z188,Z188⟩,⟨Z980,Z4733,Z980,Z980⟩,⟨(R u29 Z1502 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z7310,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3710,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1124,Z4926,Z1124,Z1124⟩,⟨(R u102 Z1749 102),(R (R Z5776 u60 60) u124 124),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2661,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z524,(R (R Z4037 u60 60) u124 124),Z524,Z524⟩,⟨Z1249,Z5110,Z1249,Z1249⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z6345 u16 16) u80 80),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2857,(R (R Z7644 u24 24) u104 104),Z2857,Z2857⟩⟩⟩,⟨⟨⟨Z87,Z3318,Z87,Z87⟩,⟨Z767,Z4382,Z767,Z767⟩,⟨Z1414,Z5347,Z1414,Z1414⟩,⟨Z2270,Z7057,Z2270,Z2270⟩⟩,⟨⟨Z261,Z3505,Z261,Z261⟩,⟨Z1009,Z4771,Z1009,Z1009⟩,⟨(R u29 Z1554 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R (R Z7405 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1147,(R (R Z4976 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u103 Z1809 103),Z5974,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7486 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z550,Z4126,Z550,Z550⟩,⟨Z1309,Z5143,Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z6543,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3355,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,(R (R Z4459 u60 60) u124 124),Z894,Z894⟩,⟨Z1450,(R (R Z5400 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2302 45),(R Z7111 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z294,Z3582,Z294,Z294⟩,⟨Z1031,(R (R Z4823 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1606,(R (R Z5635 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z482,Z3816,Z482,Z482⟩,⟨Z1181,(R (R Z5039 u60 60) u124 124),Z1181,Z1181⟩,⟨Z1831,(R (R Z6174 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u126 Z2775 126),(R Z7510 u24 24),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z569,(R (R Z4179 u60 60) u124 124),Z569,Z569⟩,⟨Z1341,(R (R Z5187 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2171,(R (R Z6782 u16 16) u80 80),Z2171,Z2171⟩,(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2996 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z580,Z4206,Z580,Z580⟩,⟨Z1347,Z5208,Z1347,Z1347⟩,⟨Z2182,(R (R Z6791 u16 16) u80 80),Z2182,Z2182⟩⟩,⟨⟨(R u65 Z130 65),Z3375,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z907,Z4494,Z907,Z907⟩,⟨(R Z1462 u124 124),(R (R Z5412 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z317,Z3595,Z317,Z317⟩,⟨Z1036,(R (R Z4835 u60 60) u124 124),Z1036,Z1036⟩,⟨(R (R Z1631 u16 16) u24 24),Z5653,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u49 Z2576 49),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z489,Z3826,Z489,Z489⟩,⟨Z1190,(R (R Z5051 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1836,(R (R Z6293 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u126 (R u102 Z2780 102) 126),Z7516,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3199 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z613 u80 80),Z4254,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2217,(R (R Z6933 u16 16) u80 80),Z2217,Z2217⟩⟩,⟨⟨Z176,Z3427,Z176,Z176⟩,⟨Z954,(R (R Z4579 u60 60) u124 124),Z954,Z954⟩,⟨(R u93 Z1486 93),Z5467,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2460 u16 16),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3644,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1101,(R (R Z4898 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5734,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,Z3881,Z508,Z508⟩,⟨Z1236,(R (R Z5085 u60 60) u124 124),Z1236,Z1236⟩,⟨(R Z1869 u104 104),(R (R Z6322 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2832 103),Z7546,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3264,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z695 u16 16),Z4331,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1402,(R (R Z5295 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2246,Z6952,Z2246,Z2246⟩⟩,⟨⟨Z193,Z3467,Z193,Z193⟩,⟨Z988,Z4741,Z988,Z988⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z7316,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z391,Z3724,Z391,Z391⟩,⟨Z1133,Z4942,Z1133,Z1133⟩,⟨(R u102 Z1757 102),Z5843,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2676 u124 124),(R (R Z7471 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z536,Z4059,Z536,Z536⟩,⟨Z1254,Z5120,Z1254,Z1254⟩,⟨Z2049,Z6362,Z2049,Z2049⟩,⟨Z2871,Z7748,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z776 u111 111),Z4406,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1421,Z5358,Z1421,Z1421⟩,⟨Z2281,(R (R Z7078 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z276,Z3533,Z276,Z276⟩,⟨Z1020,Z4789,Z1020,Z1020⟩,⟨(R u29 Z1567 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z459,Z3765,Z459,Z459⟩,⟨Z1167,Z4992,Z1167,Z1167⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R (R Z2758 u38 38) u62 62),Z7491,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,⟨Z1322,Z5153,Z1322,Z1322⟩,⟨Z2140,(R Z6606 u104 104),Z2140,Z2140⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3025 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z588 u16 16),Z4213,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1352,Z5217,Z1352,Z1352⟩,⟨(R Z2187 u110 110),(R Z6840 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨Z148,Z3385,Z148,Z148⟩,⟨Z922,(R (R Z4503 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1468 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z328,Z3616,Z328,Z328⟩,⟨Z1040,Z4852,Z1040,Z1040⟩,⟨Z1641,(R (R Z5669 u60 60) u124 124),Z1641,Z1641⟩,⟨(R u49 Z2587 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z496,Z3843,Z496,Z496⟩,⟨Z1197,Z5063,Z1197,Z1197⟩,⟨Z1847,(R (R Z6299 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u127 Z2815 127),Z7522,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z617 u80 80),Z4270,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1380,Z5261,Z1380,Z1380⟩,⟨Z2225,(R (R Z6937 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z181,Z3439,Z181,Z181⟩,⟨Z960,Z4673,Z960,Z960⟩,⟨(R u93 Z1491 93),Z5490,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩⟩,⟨⟨Z353,Z3651,Z353,Z353⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5740 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u60 60),(R (R Z7457 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,⟨Z1240,Z5095,Z1240,Z1240⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R Z6333 u16 16) u80 80),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2842,(R Z7567 u24 24),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4354,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1407,Z5303,Z1407,Z1407⟩,⟨Z2255,Z6957,Z2255,Z2255⟩⟩,⟨⟨(R u1 Z207 1),Z3493,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z993,Z4753,Z993,Z993⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3733,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1138,(R (R Z4949 u60 60) u124 124),Z1138,Z1138⟩,⟨(R Z1788 u39 39),(R (R Z5857 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z542,Z4078,Z542,Z542⟩,⟨(R u93 Z1286 93),Z5127,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6426,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,Z2879⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1437 u60 60),Z5369,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2291 u124 124),(R Z7083 u24 24),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z285,Z3542,Z285,Z285⟩,⟨Z1024,Z4802,Z1024,Z1024⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5601,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2531 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z3794,Z471,Z471⟩,⟨(R Z1172 u24 24),Z5005,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1824,Z6046,Z1824,Z1824⟩,⟨Z2764,(R Z7502 u24 24),Z2764,Z2764⟩⟩,⟨⟨Z561,Z4162,Z561,Z561⟩,⟨Z1328,Z5174,Z1328,Z1328⟩,⟨Z2156,(R (R Z6716 u16 16) u80 80),Z2156,Z2156⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3043 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z599,Z4230,Z599,Z599⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨Z2193,(R Z6857 u104 104),Z2193,Z2193⟩⟩,⟨⟨Z162,Z3408,Z162,Z162⟩,⟨Z927,Z4529,Z927,Z927⟩,⟨(R u29 Z1472 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2440,Z7204,Z2440,Z2440⟩⟩,⟨⟨(R u103 Z333 103),Z3620,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1050 29),Z4861,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1653 u80 80),Z5694,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2591 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,⟨Z1228,Z5069,Z1228,Z1228⟩,⟨Z1854,(R (R Z6306 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7527,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3244 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4302 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1388,(R (R Z5265 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2235,(R (R Z6942 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z185,Z3455,Z185,Z185⟩,⟨Z970,(R (R Z4700 u60 60) u124 124),Z970,Z970⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5496 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2493 49),Z7307,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z366,Z3694,Z366,Z366⟩,⟨(R Z1119 u24 24),Z4922,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1735 u38 38),(R (R Z5771 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2653 u60 60),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z518,Z4030,Z518,Z518⟩,⟨Z1246,Z5104,Z1246,Z1246⟩,⟨(R u103 Z2022 103),(R (R Z6341 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2848,(R Z7637 u24 24),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3305 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z746 u16 16),Z4374,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1411,Z5323,Z1411,Z1411⟩,⟨(R Z2266 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R Z244 u101 101),Z3500,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1003,Z4763,Z1003,Z1003⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5548 u60 60) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2518 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1144,(R (R Z4963 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1799,Z5966,Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,(R (R Z4111 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1299 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z6534,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2890 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4454,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1444,(R (R Z5379 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z7088,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3574,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1028,(R (R Z4810 u60 60) u124 124),Z1028,Z1028⟩,⟨(R u93 Z1593 93),Z5611,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z477,Z3800,Z477,Z477⟩,⟨Z1178,(R (R Z5018 u60 60) u124 124),Z1178,Z1178⟩,⟨Z1828,(R (R Z6110 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u126 Z2771 126),(R Z7507 u24 24),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z565,Z4173,Z565,Z565⟩,⟨Z1335,(R (R Z5180 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2161,(R (R Z6779 u16 16) u80 80),Z2161,Z2161⟩,(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z606,Z4238,Z606,Z606⟩,⟨Z1360,(R (R Z5232 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2209,Z6903,Z2209,Z2209⟩⟩,⟨⟨Z166,Z3417,Z166,Z166⟩,⟨Z933,Z4538,Z933,Z933⟩,⟨(R u29 Z1477 29),Z5458,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2452,Z7209,Z2452,Z2452⟩⟩,⟨⟨Z340,Z3637,Z340,Z340⟩,⟨(R u93 Z1082 93),(R (R Z4886 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),Z5712,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,⟨Z1232,Z5081,Z1232,Z1232⟩,⟨Z1864,(R (R Z6311 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u127 Z2828 127),Z7533,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1394,(R (R Z5274 u60 60) u124 124),Z1394,Z1394⟩,⟨(R Z2240 u111 111),Z6946,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z189,Z3462,Z189,Z189⟩,⟨Z983,Z4734,Z983,Z983⟩,⟨(R u29 Z1503 29),Z5516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z7311,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3715,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1125,Z4930,Z1125,Z1125⟩,⟨(R u102 Z1750 102),(R (R Z5780 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z525,(R (R Z4038 u60 60) u124 124),Z525,Z525⟩,⟨Z1250,Z5111,Z1250,Z1250⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R (R Z6346 u16 16) u80 80),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111)⟩,⟨(R Z2862 u24 24),(R (R Z7660 u24 24) u104 104),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨(R Z771 u80 80),Z4395,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1415,Z5348,Z1415,Z1415⟩,⟨Z2272,(R (R Z7068 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z264,Z3506,Z264,Z264⟩,⟨Z1016,Z4772,Z1016,Z1016⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3761,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨(R u103 Z1810 103),Z5978,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2734,(R (R Z7487 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,⟨Z1310,Z5144,Z1310,Z1310⟩,⟨(R u109 Z2122 109),Z6546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z900,Z4469,Z900,Z900⟩,⟨Z1451,Z5403,Z1451,Z1451⟩,⟨(R u45 Z2304 45),(R Z7116 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,⟨Z1032,Z4828,Z1032,Z1032⟩,⟨(R (R Z1627 u16 16) u24 24),Z5638,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2555 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3818,Z483,Z483⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z1832,(R (R Z6234 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u102 Z2776 102),(R Z7511 u24 24),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z573,Z4190,Z573,Z573⟩,⟨Z1342,Z5198,Z1342,Z1342⟩,⟨Z2172,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2172,Z2172⟩,(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2999,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z581,Z4207,Z581,Z581⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨(R Z2183 u110 110),(R (R Z6792 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩⟩,⟨⟨Z139,Z3378,Z139,Z139⟩,⟨Z908,Z4496,Z908,Z908⟩,⟨(R Z1463 u124 124),Z5420,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3613,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1037,Z4842,Z1037,Z1037⟩,⟨(R (R Z1632 u16 16) u24 24),Z5657,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u49 Z2577 49),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z491,Z3829,Z491,Z491⟩,⟨Z1193,Z5057,Z1193,Z1193⟩,⟨Z1837,(R (R Z6294 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2787,Z7518,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3202 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z614 u80 80),Z4258,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1370,(R (R Z5244 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2219,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2219,Z2219⟩⟩,⟨⟨Z177,Z3428,Z177,Z177⟩,⟨Z957,Z4654,Z957,Z957⟩,⟨(R u93 Z1487 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2461 u16 16),(R (R Z7296 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3645,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1102,Z4904,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5735 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z3923,Z509,Z509⟩,⟨Z1237,Z5089,Z1237,Z1237⟩,⟨(R Z1870 u104 104),(R (R Z6323 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7548,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z714,Z4342,Z714,Z714⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2247,Z6953,Z2247,Z2247⟩⟩,⟨⟨Z194,Z3488,Z194,Z194⟩,⟨Z989,Z4744,Z989,Z989⟩,⟨(R u93 Z1528 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z7317,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3725,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1134,Z4946,Z1134,Z1134⟩,⟨Z1762,(R (R Z5844 u60 60) u124 124),Z1762,Z1762⟩,⟨Z2677,(R (R Z7472 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z537,Z4062,Z537,Z537⟩,⟨(R u29 Z1255 29),Z5122,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z6374,Z2050,Z2050⟩,⟨Z2873,(R Z7797 u104 104),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3326,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z830,(R (R Z4410 u60 60) u124 124),Z830,Z830⟩,⟨Z1424,(R (R Z5360 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2283,(R (R Z7080 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R u102 Z277 102),Z3536,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1021,(R (R Z4796 u60 60) u124 124),Z1021,Z1021⟩,⟨(R u93 Z1580 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z460,Z3767,Z460,Z460⟩,⟨(R Z1169 u24 24),Z4996,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1821,Z6018,Z1821,Z1821⟩,⟨(R (R Z2759 u38 38) u62 62),Z7492,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,⟨Z1323,(R (R Z5154 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2150,Z6630,Z2150,Z2150⟩,(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3037 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z593,Z4214,Z593,Z593⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨(R Z2188 u110 110),Z6841,(R Z2188 u110 110),(R Z2188 u110 110)⟩⟩,⟨⟨Z158,Z3393,Z158,Z158⟩,⟨Z923,Z4515,Z923,Z923⟩,⟨(R u29 Z1469 29),Z5432,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R (R Z7201 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z329,Z3617,Z329,Z329⟩,⟨Z1041,Z4854,Z1041,Z1041⟩,⟨Z1643,Z5688,Z1643,Z1643⟩,⟨(R u49 Z2588 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z497,Z3847,Z497,Z497⟩,⟨Z1198,Z5066,Z1198,Z1198⟩,⟨Z1848,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1848,Z1848⟩,⟨(R u103 Z2816 103),Z7524,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z618,Z4274,Z618,Z618⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨Z2229,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2229,Z2229⟩⟩,⟨⟨Z182,Z3451,Z182,Z182⟩,⟨Z962,(R (R Z4683 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1493 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z3689,Z354,Z354⟩,⟨(R Z1116 u24 24),Z4911,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R Z2650 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z513,Z4006,Z513,Z513⟩,⟨Z1241,Z5097,Z1241,Z1241⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z6334 u16 16) u80 80),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2843,(R Z7572 u24 24),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3298 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z722 u110 110),(R (R Z4357 u60 60) u124 124),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1408,(R (R Z5304 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2257,Z6958,Z2257,Z2257⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z997,Z4755,Z997,Z997⟩,⟨(R u93 Z1532 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3735,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1140,Z4953,Z1140,Z1140⟩,⟨Z1789,(R (R Z5863 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2681,(R (R Z7478 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z543,Z4083,Z543,Z543⟩,⟨(R u93 Z1287 93),Z5128,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u39 39),(R (R Z6463 u24 24) u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3335,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4429,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1440,(R (R Z5370 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2292 u124 124),Z7084,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3564,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1025,Z4803,Z1025,Z1025⟩,⟨(R u93 Z1590 93),Z5603,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z3795,Z472,Z472⟩,⟨(R Z1173 u24 24),Z5007,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1825,(R Z6055 u24 24),Z1825,Z1825⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7503 u24 24),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z562,Z4170,Z562,Z562⟩,⟨Z1329,(R (R Z5175 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2157,(R (R Z6733 u16 16) u80 80),Z2157,Z2157⟩,(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3044 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z600,Z4234,Z600,Z600⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2197,Z6863,Z2197,Z2197⟩⟩,⟨⟨Z163,Z3412,Z163,Z163⟩,⟨Z930,Z4534,Z930,Z930⟩,⟨(R u29 Z1474 29),Z5443,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2446,Z7205,Z2446,Z2446⟩⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,⟨(R u93 Z1070 93),Z4862,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1654,(R (R Z5699 u60 60) u124 124),Z1654,Z1654⟩,⟨(R u113 Z2602 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z3855,Z501,Z501⟩,⟨Z1229,(R (R Z5070 u60 60) u124 124),Z1229,Z1229⟩,⟨Z1858,(R (R Z6307 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u127 Z2822 127),Z7529,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3246 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4303 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1389,Z5270,Z1389,Z1389⟩,⟨(R Z2236 u111 111),(R (R Z6943 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z186,Z3456,Z186,Z186⟩,⟨Z971,(R (R Z4710 u60 60) u124 124),Z971,Z971⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R Z7308 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3707,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1121 u24 24),Z4923,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1736,Z5774,Z1736,Z1736⟩,⟨(R Z2654 u60 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z519,Z4031,Z519,Z519⟩,⟨Z1247,Z5105,Z1247,Z1247⟩,⟨(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R Z6342 u16 16) u80 80),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111)⟩,⟨Z2852,(R Z7638 u24 24),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3306 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z747 u16 16),Z4378,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1412,(R (R Z5324 u60 60) u124 124),Z1412,Z1412⟩,⟨(R Z2267 u60 60),Z7054,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z247,Z3501,Z247,Z247⟩,⟨Z1004,(R (R Z4765 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5567,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2519 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z429,Z3758,Z429,Z429⟩,⟨Z1145,Z4968,Z1145,Z1145⟩,⟨Z1800,(R (R Z5970 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,⟨Z1304,Z5141,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6541,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4455,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1445,Z5398,Z1445,Z1445⟩,⟨(R u45 Z2298 45),Z7092,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u102 Z292 102),Z3575,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1029,Z4814,Z1029,Z1029⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5614 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2552 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z478,Z3811,Z478,Z478⟩,⟨Z1179,Z5037,Z1179,Z1179⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,⟨Z2773,(R Z7508 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z567,Z4174,Z567,Z567⟩,⟨Z1336,Z5183,Z1336,Z1336⟩,⟨Z2164,(R (R Z6780 u16 16) u80 80),Z2164,Z2164⟩,(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z607,Z4239,Z607,Z607⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨Z2210,Z6907,Z2210,Z2210⟩⟩,⟨⟨Z167,Z3418,Z167,Z167⟩,⟨Z934,(R (R Z4542 u60 60) u124 124),Z934,Z934⟩,⟨(R u29 Z1483 29),Z5459,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2457 u16 16),Z7213,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3639,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1083 93),Z4890,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),Z5713,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2612 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨Z1233,Z5082,Z1233,Z1233⟩,⟨(R Z1865 u104 104),(R (R Z6314 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2829 103),Z7534,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z671,Z4322,Z671,Z671⟩,⟨Z1395,Z5292,Z1395,Z1395⟩,⟨(R Z2241 u111 111),Z6948,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z190,Z3463,Z190,Z190⟩,⟨Z984,Z4735,Z984,Z984⟩,⟨(R u29 Z1505 29),Z5517,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2502 49),Z7313,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1128,Z4932,Z1128,Z1128⟩,⟨(R u102 Z1751 102),(R (R Z5783 u60 60) u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2667,(R (R Z7468 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z530,(R (R Z4039 u60 60) u124 124),Z530,Z530⟩,⟨Z1251,(R (R Z5112 u60 60) u124 124),Z1251,Z1251⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R Z6347 u16 16) u80 80),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R Z2864 u24 24),(R (R Z7661 u24 24) u104 104),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4398,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1416,(R (R Z5349 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2273,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R Z269 u38 38),Z3527,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1017,Z4773,Z1017,Z1017⟩,⟨(R u29 Z1556 29),Z5573,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1160,Z4981,Z1160,Z1160⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨Z2747,(R (R Z7488 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,⟨Z1315,(R (R Z5145 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z6567,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z901,Z4470,Z901,Z901⟩,⟨Z1453,Z5404,Z1453,Z1453⟩,⟨(R u45 Z2307 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z302,Z3591,Z302,Z302⟩,⟨Z1033,Z4831,Z1033,Z1033⟩,⟨(R Z1628 u24 24),(R (R Z5640 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2556 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z3820,Z485,Z485⟩,⟨Z1183,(R (R Z5044 u60 60) u124 124),Z1183,Z1183⟩,⟨Z1833,Z6238,Z1833,Z1833⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7512,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z574,Z4194,Z574,Z574⟩,⟨Z1343,Z5201,Z1343,Z1343⟩,⟨Z2176,(R (R Z6786 u16 16) u80 80),Z2176,Z2176⟩,(R u126 Z2990 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33673 ok33673)
