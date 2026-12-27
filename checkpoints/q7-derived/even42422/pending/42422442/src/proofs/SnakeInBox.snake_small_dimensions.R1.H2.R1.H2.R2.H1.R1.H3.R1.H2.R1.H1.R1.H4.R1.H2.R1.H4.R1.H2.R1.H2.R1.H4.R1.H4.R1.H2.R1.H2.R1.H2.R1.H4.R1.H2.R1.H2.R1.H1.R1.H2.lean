import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s12789 : Store4 := (node (node (node (node (node (lf 548869) (lf 118210990497927) (lf 3342703) (lf 963870387090407478)) (node (lf 1728659) (lf 1761367) (lf 109962438402120) (lf 105558217064500)) (node (lf 8560118009301034123428) (lf 15101313232) (lf 92368640835600) (lf 114362497499206)) (node (lf 12416524441) (lf 3408153) (lf 864774695634239512) (lf 12416524441))) (node (node (lf 10134560903) (lf 57730333745221) (lf 92368640958480) (lf 1008923975550238806)) (node (lf 100615985504407) (lf 53332287348809) (lf 900827140072210486) (lf 7896107289032050409536)) (node (lf 91277957943850287122169894) (lf 15638257865) (lf 7895990169053459496976) (lf 8781587035567761784900)) (node (lf 4362592311) (lf 3375413) (lf 92369580294174) (lf 4362592311))) (node (node (lf 1138699) (lf 1495245659191222340) (lf 711652308504789016) (lf 900825483422728236)) (node (lf 14563877015) (lf 680011) (lf 963880284506996808) (lf 1107993268392067099)) (node (lf 106114751733905) (lf 16040927409) (lf 79170474967056) (lf 106114751733905)) (node (lf 864796144030826654) (lf 3547567) (lf 783713200071098398) (lf 864796144030826654))) (node (node (lf 11745239183) (lf 1712329) (lf 864777994370547742) (lf 7084369475098456277038)) (node (lf 1400995) (lf 1843423) (lf 684626311687372816) (lf 7674728318260832927758)) (node (lf 9076653869361651826838) (lf 15638143161) (lf 963862689435271192) (lf 9076653869361651826838)) (node (lf 614467) (lf 3539287) (lf 963857187447865374) (lf 614467)))) (node (node (node (lf 1138823) (lf 8486466154191170060422) (lf 3219847) (lf 105564391243840)) (node (lf 1237015) (lf 103366625961301253300994070) (lf 117659019796566) (lf 5637767220)) (node (lf 3154485291) (lf 106994141370981130044981282) (lf 963862688898400272) (lf 13959692368)) (node (lf 516123) (lf 3408159) (lf 1008889885857579032) (lf 516123))) (node (node (lf 40133852274697) (lf 8560262142083443769540) (lf 819744752043212816) (lf 95663149137964)) (node (lf 100615985488019) (lf 53332287234073) (lf 900827140743299136) (lf 963875879145603136)) (node (lf 8781442908838841073806) (lf 15638012073) (lf 963849490866274320) (lf 8781442908838841073806)) (node (lf 4228309039) (lf 3408183) (lf 92369580621854) (lf 4228309039))) (node (node (lf 1187979) (lf 16040845455) (lf 819738699561877528) (lf 1008911876090232876)) (node (lf 253979) (lf 1827019) (lf 117660831105100) (lf 7305793433487435923464)) (node (lf 3691421747) (lf 130857454665904) (lf 711652306961285144) (lf 3691421747)) (node (lf 96718788228421268288241712) (lf 3391821) (lf 86866519293982) (lf 96718788228421268288241712))) (node (node (lf 10671480967) (lf 15101206729) (lf 86867056287774) (lf 864786791604420654)) (node (lf 55528894341157) (lf 1826975) (lf 7895891089861657165840) (lf 11006902308)) (node (lf 31339772813337) (lf 1720445434319323198) (lf 864774695634173976) (lf 31339772813337)) (node (lf 1663171) (lf 3473755) (lf 11274977324) (lf 1663171)))) (node (node (node (lf 1335435) (lf 57729259987013) (lf 3441023) (lf 109962437754952)) (node (lf 47830836371475) (lf 8191327264458147414166) (lf 123158389915744) (lf 864791189114060854)) (node (lf 1351106279510458404) (lf 7986864231) (lf 900799095143497744) (lf 936839990548758566)) (node (lf 1564851) (lf 3522847) (lf 864774696976515096) (lf 1564851))) (node (node (lf 92919001391241) (lf 5167996939) (lf 900827137522073616) (lf 5100699692)) (node (lf 118209782210711) (lf 14564270233) (lf 107215269298240) (lf 963880277192048712)) (node (lf 35737416622125) (lf 7449927727) (lf 7896026197850478526480) (lf 35737416622125)) (node (lf 516143) (lf 3391803) (lf 86864908615710) (lf 516143))) (node (node (lf 25840603766799) (lf 1071978771065159822) (lf 83568521404440) (lf 123151745450028)) (node (lf 86441664369572064459407374) (lf 6510321741) (lf 123151745450051) (lf 7674737322161552801800)) (node (lf 1387141674337476658) (lf 13798700558169410289718) (lf 7084261376612771282968) (lf 1387141674337476658)) (node (lf 11806492703664571351088) (lf 3375445) (lf 7379562407478526738462) (lf 11806492703664571351088))) (node (node (lf 1225023082331250696) (lf 5839167571) (lf 1008893184392585246) (lf 95663149383726)) (node (lf 127005338443943) (lf 70925010280529) (lf 6420178585559972954128) (lf 11812208688)) (node (lf 106115288719513) (lf 3293443) (lf 1008889885857513496) (lf 106115288719513)) (node (lf 46734412128261) (lf 3408225) (lf 864786797241565230) (lf 46734412128261)))) (node (node (node (lf 873787397950750854) (lf 57730333745223) (lf 684626312694005776) (lf 117659019165772)) (node (lf 87421443301523) (lf 1777753) (lf 107214061338670) (lf 963870381587398710)) (node (lf 61026184060943) (lf 15503777959) (lf 1008885487811002384) (lf 7674737355146901635140)) (node (lf 4362575925) (lf 3457325) (lf 83568521478168) (lf 4362575925))) (node (node (lf 756688309946753158) (lf 12249052440094493458500) (lf 107212048072720) (lf 864791188308672556)) (node (lf 1253401) (lf 761931) (lf 1008913531800387648) (lf 13288128539)) (node (lf 106114751783081) (lf 1958063) (lf 864770298930003984) (lf 106114751783081)) (node (lf 12953575583) (lf 3408193) (lf 86866519228446) (lf 12953575583))) (node (node (lf 87420906365063) (lf 53331750395977) (lf 92369916772382) (lf 95662612316206)) (node (lf 122058542669966) (lf 6510338079) (lf 5829855753602429288464) (lf 8560262102494514708488)) (node (lf 93696104730988573316399126) (lf 2023609) (lf 8264852997332330070040) (lf 93696104730988573316399126)) (node (lf 12953567408) (lf 3539285) (lf 8265006123018195828766) (lf 12953567408))) (node (node (lf 114910844559497) (lf 12544200349672429731908) (lf 100066833752118) (lf 100060658843700)) (node (lf 8486285992611741450374) (lf 12987084341976450695248) (lf 711647911062257680) (lf 114362363281476)) (node (lf 12416639129) (lf 3326217) (lf 783709903683698712) (lf 12416639129)) (node (lf 1614018) (lf 3514795) (lf 105564391079988) (lf 1614018))))) (node (node (node (node (lf 548871) (lf 127007083520135) (lf 3482023) (lf 1008906383364194358)) (node (lf 14161207443) (lf 65426915254295) (lf 11275624524) (lf 105558753935412)) (node (lf 8560118005452542083208) (lf 15101264080) (lf 900812294115098640) (lf 118760544075846)) (node (lf 516157) (lf 3424537) (lf 83567984410648) (lf 516157))) (node (node (lf 10134610055) (lf 48933166948361) (lf 89619861700624) (lf 95661001654316)) (node (lf 118208171548823) (lf 53332287348761) (lf 100061195821110) (lf 105558754033728)) (node (lf 91277957943850287122169870) (lf 15638257833) (lf 8264925050528321617936) (lf 7969930297422576746566)) (node (lf 4362592303) (lf 3391797) (lf 819747501761806366) (lf 4362592303))) (node (node (lf 1171595) (lf 14027415695) (lf 92369916723224) (lf 105558217064492)) (node (lf 101715094462601) (lf 614427) (lf 5637767235) (lf 107760730013723)) (node (lf 12953460905) (lf 1908945) (lf 963849490866470928) (lf 12953460905)) (node (lf 1581121) (lf 3195205) (lf 7379481342685233922078) (lf 1581121))) (node (node (lf 96217938911371) (lf 1843409) (lf 900827138461597726) (lf 8264961095818015064110)) (node (lf 1466531) (lf 15101321375) (lf 6715299469142098378768) (lf 118757322850326)) (node (lf 9076653868811560468630) (lf 135255501242552) (lf 1008898685709058072) (lf 9076653868811560468630)) (node (lf 680003) (lf 3359067) (lf 1008893184392658974) (lf 680003)))) (node (node (node (lf 1204359) (lf 1646665) (lf 3416479) (lf 963875884648546368)) (node (lf 30238650343447) (lf 103367511432038939215151126) (lf 117659019165763) (lf 117653516156980)) (node (lf 11745452171) (lf 1892547) (lf 1008898685172187152) (lf 127557845188696)) (node (lf 417835) (lf 3440927) (lf 7084369463003828371480) (lf 417835))) (node (node (lf 9739988966106397196292) (lf 8560226109437932765320) (lf 864780748316999696) (lf 963865983540641836)) (node (lf 118208171532435) (lf 119311441666201) (lf 105558217089088) (lf 1008911876090396736)) (node (lf 8781505959783715618958) (lf 7449960523) (lf 1008885487811067920) (lf 8781505959783715618958)) (node (lf 4228309023) (lf 3424567) (lf 963862689837924382) (lf 4228309023))) (node (node (lf 1179786) (lf 1071978771065159878) (lf 864774695835664408) (lf 5637767212)) (node (lf 1302559) (lf 1728715) (lf 123151745384515) (lf 7674728314962298044424)) (node (lf 3557187603) (lf 2023543) (lf 6420178589958019465240) (lf 3557187603)) (node (lf 11806492703664705601592) (lf 3440973) (lf 1008893184392462366) (lf 11806492703664705601592))) (node (node (lf 11745353871) (lf 14027399313) (lf 107212987596830) (lf 7896071250339426730030)) (node (lf 1351842) (lf 1843297) (lf 8264825971336519286800) (lf 11141120038)) (node (lf 35737953558553) (lf 1720445433782452286) (lf 83567984345112) (lf 35737953558553)) (node (lf 1728707) (lf 3539291) (lf 117659019165740) (lf 1728707)))) (node (node (node (lf 1597579) (lf 40136939708425) (lf 3473791) (lf 963880282695057480)) (node (lf 47830836371463) (lf 9076770979996205891734) (lf 109964249595948) (lf 864791189650931766)) (node (lf 1351112876781576234) (lf 16577847527) (lf 79169937834000) (lf 882802292578353200)) (node (lf 1564843) (lf 3375405) (lf 7896071238244798824472) (lf 1564843))) (node (node (lf 110511187435657) (lf 12175328511995280900106) (lf 79169938022416) (lf 5637570604)) (node (lf 7896026205551489900690) (lf 1008925627905540248) (lf 963875879145463872) (lf 963880277192114248)) (node (lf 26941189365777) (lf 1648378493627318318) (lf 8264961079325340647440) (lf 26941189365777)) (node (lf 516127) (lf 3506491) (lf 819741997224263710) (lf 516127))) (node (node (lf 25840603750411) (lf 1071978771065127054) (lf 963853888912646168) (lf 1008923970718318636)) (node (lf 104464276177038) (lf 6241820749) (lf 123158389325908) (lf 7969885227341442498568)) (node (lf 65424633258023) (lf 16577781975) (lf 711652309108768792) (lf 65424633258023)) (node (lf 106115624272048) (lf 3391829) (lf 864777994974527518) (lf 106115624272048))) (node (node (lf 9731956873) (lf 14430134419) (lf 11275624492) (lf 963865983540887598)) (node (lf 127005875314855) (lf 106390194929471084095537232) (lf 711647909451644944) (lf 107764488110136)) (node (lf 12953526455) (lf 3449251) (lf 783709901536215064) (lf 12953526455)) (node (lf 97926681079912863791333380) (lf 3440993) (lf 95668786593838) (lf 97926681079912863791333380)))) (node (node (node (lf 1105927) (lf 48933166964745) (lf 734173610343907344) (lf 123156577386572)) (node (lf 100615582834835) (lf 53332287348821) (lf 109964249595956) (lf 8265105215404137693238)) (node (lf 61026049810471) (lf 9076870068535266164902) (lf 783705503489703952) (lf 7969885260326791331908)) (node (lf 4362575917) (lf 3506477) (lf 1008889885857775640) (lf 4362575917))) (node (node (lf 900803498022609030) (lf 1495239061920104516) (lf 963849490866397200) (lf 100060658843692)) (node (lf 1261056275853262856) (lf 778323) (lf 109964249628744) (lf 14496235547)) (node (lf 11879702697) (lf 1958121) (lf 7896071233846752313360) (lf 11879702697)) (node (lf 12819292335) (lf 3473729) (lf 86867056099358) (lf 12819292335))) (node (node (lf 9731956871) (lf 44535388905489) (lf 92369580482590) (lf 95663149187118)) (node (lf 999903581552427150) (lf 778327) (lf 756688309945827344) (lf 9530507278)) (node (lf 7010591510958326464662) (lf 16577798329) (lf 864783497632940056) (lf 7010591510958326464662)) (node (lf 12953518256) (lf 3359063) (lf 900806791993557022) (lf 12953518256))) (node (node (lf 936845489248256136) (lf 1531274456747122770) (lf 105564391891008) (lf 963870381587218484)) (node (lf 8486322021408760414342) (lf 12987084341976450662480) (lf 711647911599128592) (lf 118760409858116)) (node (lf 106115288604825) (lf 3326223) (lf 7895990173451506008088) (lf 106115288604825)) (node (lf 14430052551) (lf 3539297) (lf 11274911796) (lf 14430052551))))) (node (node (node (node (lf 548883) (lf 15503909063) (lf 3342711) (lf 900825489865244736)) (node (lf 1253523) (lf 65426780905495) (lf 11274977347) (lf 963875879145439284)) (node (lf 8560118009301034123400) (lf 843843) (lf 92368641032208) (lf 127556637229126)) (node (lf 499755) (lf 3522841) (lf 83568521281560) (lf 499755))) (node (node (lf 13355901063) (lf 48933703852041) (lf 783715955024183312) (lf 864786790262095916)) (node (lf 100615582834823) (lf 53332287332425) (lf 107214598209590) (lf 963875879145537600)) (node (lf 7010555477762724118670) (lf 1908937) (lf 819734300642934800) (lf 972891877311971408)) (node (lf 4362592287) (lf 3522869) (lf 864783498035593246) (lf 4362592287))) (node (node (lf 1400971) (lf 13624729743) (lf 92369177829400) (lf 105558753935404)) (node (lf 119307280507017) (lf 12765570287955020955674) (lf 13086916684) (lf 118756383326216)) (node (lf 11879653521) (lf 1712305) (lf 963849490866536464) (lf 11879653521)) (node (lf 70922862534705) (lf 3195211) (lf 8264925058224903012382) (lf 70922862534705))) (node (node (lf 10671480971) (lf 15101206673) (lf 86866519416862) (lf 7379562416274619760686)) (node (lf 1351717) (lf 1827031) (lf 7084234350616960499728) (lf 10067378198)) (node (lf 1515577) (lf 8658018415) (lf 783709901133545496) (lf 1515577)) (node (lf 1614019) (lf 3391835) (lf 1008893184392724510) (lf 1614019)))) (node (node (node (lf 1597575) (lf 44535120453701) (lf 3359103) (lf 1008911880922333248)) (node (lf 47830836387863) (lf 119311441748119) (lf 123156577935456) (lf 117653516222516)) (node (lf 95668988559498) (lf 15436628130) (lf 79168327221264) (lf 14496563288)) (node (lf 417819) (lf 3473695) (lf 8264961083723387158552) (lf 417819))) (node (node (lf 9740205138888510980100) (lf 8560262138234951729288) (lf 864770297789153296) (lf 1008901980485435436)) (node (lf 100615985488007) (lf 14564384921) (lf 107215269232704) (lf 8265105220901695832128)) (node (lf 8781505959233624260750) (lf 1957999) (lf 819734302119346192) (lf 8781505959233624260750)) (node (lf 516151) (lf 3522871) (lf 1008898686111711262) (lf 516151))) (node (node (lf 1171471) (lf 999913480043151502) (lf 900803493190197272) (lf 117653516156972)) (node (lf 10551960982613777399830) (lf 14899888330) (lf 117653516222531) (lf 7969876220142187741192)) (node (lf 7717953587) (lf 7986896983) (lf 711652307498156056) (lf 7717953587)) (node (lf 11806492703664705601584) (lf 3457357) (lf 7084369466302363254814) (lf 11806492703664705601584))) (node (node (lf 1187857) (lf 15101206673) (lf 963857187447791646) (lf 8265006131814288850990)) (node (lf 1368103) (lf 70925010313305) (lf 756691608480759824) (lf 107763951239216)) (node (lf 35737953542169) (lf 1720439936224313406) (lf 83568521216024) (lf 35737953542169)) (node (lf 46734412161093) (lf 3318163) (lf 123156577386540) (lf 46734412161093)))) (node (node (node (lf 1335443) (lf 48933703852103) (lf 3506559) (lf 1008916278968844360)) (node (lf 47832447049751) (lf 9076798002144061472918) (lf 900827139535339566) (lf 7896071254737473241142)) (node (lf 1351112876781576228) (lf 16040911015) (lf 79170474704912) (lf 936845488106897456)) (node (lf 1466539) (lf 3391789) (lf 8265006119719660945432) (lf 1466539))) (node (node (lf 110512261177481) (lf 44535388921925) (lf 107212048007184) (lf 117653515960364)) (node (lf 7896026202252887867526) (lf 778333) (lf 1008911876090232867) (lf 117653516222540)) (node (lf 35737416622097) (lf 1958119) (lf 7379562399781945344016) (lf 35737416622097)) (node (lf 12953575607) (lf 3350935) (lf 864777994169057310) (lf 12953575607))) (node (node (lf 9961448974183116652550) (lf 1071978770662473870) (lf 963853888912908312) (lf 819750793317351470)) (node (lf 122056462221454) (lf 6510338135) (lf 1008923970718318659) (lf 8560181037701221892104)) (node (lf 93694038668630720082395158) (lf 16577781943) (lf 711652309645639704) (lf 93694038668630720082395158)) (node (lf 106115624272048) (lf 3424597) (lf 864777995511398430) (lf 106115624272048))) (node (node (lf 11879456911) (lf 117661905731730) (lf 95668787241006) (lf 8265105211006091182126)) (node (lf 127005875364007) (lf 12986944728738600517712) (lf 6715326490739862650896) (lf 108863999754296)) (node (lf 101717107875993) (lf 3547567) (lf 7084333434206809341976) (lf 101717107875993)) (node (lf 97926681115943859833552900) (lf 3473761) (lf 963865989043896366) (lf 97926681115943859833552900)))) (node (node (node (lf 1543626759) (lf 48933703852101) (lf 878288798419763216) (lf 117659019165780)) (node (lf 118207768879251) (lf 48934106603593) (lf 5637693492) (lf 900825483691229248)) (node (lf 61026049810447) (lf 1908967) (lf 783705505100316688) (lf 891820486949388356)) (node (lf 4094074925) (lf 3359023) (lf 1008889885857841176) (lf 4094074925))) (node (node (lf 900812294115631238) (lf 1495245659191222346) (lf 963877532305375248) (lf 100061195714604)) (node (lf 1261056277933662230) (lf 778315) (lf 109956800512067) (lf 1048603)) (node (lf 12953460911) (lf 1958097) (lf 8265006115321614434320) (lf 12953460911)) (node (lf 12819292319) (lf 3506497) (lf 963857187447603230) (lf 12819292319))) (node (node (lf 96217938927759) (lf 53331750395921) (lf 878297595452440606) (lf 963865983540690990)) (node (lf 1351843) (lf 6376054815) (lf 684626311150501904) (lf 747675612059320334)) (node (lf 9076653869361651925158) (lf 1908921) (lf 92369177903128) (lf 9076653869361651925158)) (node (lf 565315) (lf 3408215) (lf 8265042151815214858270) (lf 565315))) (node (node (lf 1237139) (lf 1531274456545771588) (lf 105564391104576) (lf 1008906378532012084)) (node (lf 97318121824393) (lf 12987084341976316444752) (lf 7895918111459421437968) (lf 127556503011396)) (node (lf 12953526441) (lf 3457297) (lf 8264925054926368129048) (lf 12953526441)) (node (lf 15503794375) (lf 3309923) (lf 117659019165748) (lf 15503794375))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15503777927) (lf 3449251) (lf 105564391178304)) (node (lf 1245330) (lf 103367511432038939215151174) (lf 13087604820) (lf 1008911876090232884)) (node (lf 8560118009301034107016) (lf 942147) (lf 92368641097744) (lf 13288603718)) (node (lf 499739) (lf 3359007) (lf 963853888912785432) (lf 499739))) (node (node (lf 13356032135) (lf 119310502125765) (lf 878297594512916496) (lf 95662612267052)) (node (lf 118207768879239) (lf 53332287332377) (lf 1008906378532118582) (lf 1008911876090331200)) (node (lf 8781505959783715651750) (lf 1908905) (lf 79169937899536) (lf 8781505959783715651750)) (node (lf 532543) (lf 3359031) (lf 92369580556318) (lf 532543))) (node (node (lf 1663115) (lf 14966907023) (lf 783709901133471768) (lf 963875879145439276)) (node (lf 972878684850667656) (lf 1827027) (lf 117653516156995) (lf 9127854088)) (node (lf 12953460881) (lf 15638077617) (lf 8265105194513416765456) (lf 12953460881)) (node (lf 11806208975238779568176) (lf 3375437) (lf 864777994169122846) (lf 11806208975238779568176))) (node (node (lf 96217938911367) (lf 1712273) (lf 107212987531294) (lf 864786791067549742)) (node (lf 29140078338053) (lf 14967038111) (lf 684626313834856464) (lf 792716006379618326)) (node (lf 35737953558581) (lf 1720445434319454270) (lf 83566373732376) (lf 35737953558581)) (node (lf 1630403) (lf 3440987) (lf 8265105202209998159902) (lf 1630403)))) (node (node (node (lf 1204363) (lf 48933166964805) (lf 3383707) (lf 109962437689416)) (node (lf 47832447000599) (lf 9076798002144061571270) (lf 123156577386563) (lf 1008923970718318644)) (node (lf 11068316686594672508964) (lf 1892455) (lf 864770297587662864) (lf 792724802472640550)) (node (lf 11584834534455200006170) (lf 3490079) (lf 864774696439644184) (lf 11584834534455200006170))) (node (node (lf 84122371432583) (lf 7181279307) (lf 878307490117713936) (lf 100059182432300)) (node (lf 118208171532423) (lf 15101272217) (lf 105558753960000) (lf 109956800544840)) (node (lf 1450033) (lf 7449960495) (lf 819734302656217104) (lf 1450033)) (node (lf 4228243487) (lf 3359035) (lf 783713199668428830) (lf 4228243487))) (node (node (lf 17043571204107) (lf 1071971074081079438) (lf 83567984533528) (lf 123151745384492)) (node (lf 10551960982613777399822) (lf 6510321749) (lf 117660831105108) (lf 8560172030501967134728)) (node (lf 100067571941522) (lf 7986667575) (lf 6715326495137909162008) (lf 100067571941522)) (node (lf 11806492703664705568816) (lf 3490125) (lf 819741998700740638) (lf 11806492703664705568816))) (node (node (lf 1225023082331250702) (lf 1728595) (lf 963877533244899358) (lf 900815588086579246)) (node (lf 100617059377319) (lf 70925010313297) (lf 711647908914774032) (lf 108863462883376)) (node (lf 106115288719529) (lf 8657838145) (lf 963853888912719896) (lf 106115288719529)) (node (lf 55531042086981) (lf 3375457) (lf 95668786331694) (lf 55531042086981)))) (node (node (node (lf 1597587) (lf 44535120453641) (lf 3539327) (lf 11274977356)) (node (lf 84023517546408279781031942) (lf 9076798001593970114710) (lf 107214061273134) (lf 100061195894838)) (node (lf 61026184060967) (lf 16577781959) (lf 963849490866208784) (lf 1071953476928258096)) (node (lf 12752142506) (lf 3440941) (lf 8265042148516679974936) (lf 12752142506))) (node (node (lf 110512261243017) (lf 12249052440094493458500) (lf 79170474893328) (lf 123151745187884)) (node (lf 7896026205551489900678) (lf 761939) (lf 1008911876090257472) (lf 13153894427)) (node (lf 35737416605713) (lf 16040911023) (lf 864770298393133072) (lf 35737416605713)) (node (lf 12953575599) (lf 3375425) (lf 900806791724892190) (lf 12953575599))) (node (node (lf 87420906365067) (lf 1712209) (lf 1008889885857701912) (lf 864786790262145070)) (node (lf 122058542669974) (lf 794719) (lf 1008923977362178134) (lf 7969930263337716285448)) (node (lf 93696104730989123407855638) (lf 16577650871) (lf 7895918115857467949080) (lf 93696104730989123407855638)) (node (lf 12953567416) (lf 3473749) (lf 7896071241543333707806) (lf 12953567416))) (node (node (lf 14026940559) (lf 12544200349672429731908) (lf 11275624500) (lf 864791188308672564)) (node (lf 127005875298439) (lf 12987084341976450695256) (lf 7084261372214724771856) (lf 108864805060676)) (node (lf 12416639145) (lf 3211529) (lf 783709903146827800) (lf 12416639145)) (node (lf 13423386818) (lf 3490145) (lf 1008901985317683246) (lf 13423386818)))) (node (node (node (lf 9597689991) (lf 44535120437257) (lf 92369916657680) (lf 123156577386580)) (node (lf 87421443301511) (lf 48934106603545) (lf 123151745310772) (lf 900825484228100160)) (node (lf 61026049777679) (lf 15638257865) (lf 783705505637187600) (lf 7969930296323065118788)) (node (lf 1564735) (lf 3457327) (lf 8265105198911463276568) (lf 1564735))) (node (node (lf 900812294652502150) (lf 1495245658989871172) (lf 1008895936393117712) (lf 1008906378532012076)) (node (lf 12416393367) (lf 778267) (lf 109964249694280) (lf 972885277557686299)) (node (lf 11879702673) (lf 1958065) (lf 7896107262643771342864) (lf 11879702673)) (node (lf 12819226783) (lf 3522881) (lf 1008893184392396830) (lf 12819226783))) (node (node (lf 10671497359) (lf 53331750363153) (lf 86865915314206) (lf 1008901980485484590)) (node (lf 1368227) (lf 778271) (lf 6420151563962208682000) (lf 792711608333107214)) (node (lf 9076626847213796245654) (lf 1777849) (lf 92369177968664) (lf 9076626847213796245654)) (node (lf 581699) (lf 3424599) (lf 86867056361502) (lf 581699))) (node (node (lf 1466515) (lf 1531274456747122756) (lf 107215269986368) (lf 900825483422728244)) (node (lf 128105521160329) (lf 15101313240) (lf 8264852992934283558928) (lf 13154385988)) (node (lf 12953526425) (lf 3326231) (lf 819738698689445912) (lf 12953526425)) (node (lf 127008023060679) (lf 3211631) (lf 123156577386548) (lf 127008023060679))))))
set_option maxRecDepth 524288 in
private def p12789 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x101e0d6834f080e1d323e1c7270ee51f060d081ca8f1b06ac3c6475d812a0b740ab875d01991efe0db87668f7b066c08946e781161b9a3ddc2df036603323b9c1b30ee51ee6130831f03fa08aa1ccc2e507311ede196804d025102de05b81288f231e441b5474f8eca06cc16f874e8f6b03c409447b38f321ec206cc2e90e5a03623d8c19b03991ebe1c5838301791d6e3ad824e8f430b7414f87a0831f0e3c0c742c383da0b0613b82c1046d08f6089872f07360b0c1da823c813306c41ce8098821f0424087401f803e00e23d6c23d058209ea3d5c27105170b74145409f813e0f923d4c2610f49075e0dc81d68f270d2c04487928f4f01941f247a583fa093a3d1c31d06c51e86138828a881b06cc16f840d0ec91e7e15681608f3b07ec125c2e504951e6e16e81b30e9a0254206438186ae0e020acc75d02b10f8e16f873a87330f8c148438d87320e3215fc25b057d036603280d886db0d2c196836c8f330eec09547918f22105a100c0a7040205823cbc25b03da08ea3c9c785081b103406642bf83da0ed411d412185be1e4a04cc2bf024101a604f809880cb01a40324067835e033a031c06700c51e3e02881af0f1d0ca639481cc806f0ca409d803680c7018c00c479583ca079c114479380a2033a082c729038d02d600780b4806f03bc01b81048f230efc0e5478f85ba033a3c6c09505ba03323c5c0f502b91e261aa830c8f0f0cd4186425185ca0942395c1af0e5508ce0f082328f0b0b7c3c2474d835a1d3206dc2e901b51e160d9836882b703bc0ad474d85b61d323c1c19b026e071a06dc1bf00d6036a1b3c36f05ae0bda145c28b01990afe0e8836b06ce0afc0a9c15305291e0616e808d01991dfe15182fa8efb0ba43bdc05f01b11de617b87338e660da239ec1bb0e791dde0dc87668eeb0604080477385be033a07cc7290395009e01380f88ee30ee40e343bb87320eea3b7c2d90ed900d601a8329045502be0d281ca815702ac0578018816306f417380b101ad02860de80a101a5028e17380a301a902b60de80ad01a51db60678115870e0bda088c115030a04423b5c13b0ed50ebe17283af04a91dae0778128832709c414f827a820f00c40a281068257066c0988768825304ac0c981288ed30424089473781de1cdc093441188220da20bdc17b0ec51d9e0bf81d6816f02dc1274765836605f616f836a828305f40a047638286076a103c1b7027a07620c5c3950746062a083c181064e041a02dc05b066a081c127418b8226062c0a84761834e0da20e9c16f03a5009601280c6846b08d413b475f8696022407d475d87560e2a3adc20506191d660bf81da8eaf0abc3aac2e105fd1d4e170826584ca0c023a8c1b502e6075a2e1c1b10366170a3a7c40d019d1d361a78368828305040ed473d81de04920b8c1b502e2075a395c0510266033c39e837d071901f603e80c1010d008e011872a829f01fc0a743a1852a0e840a8472f852a0e4c089440f85ce0362205c14f032d0ece1ee8286821b04340cb4247847a0f341d94245848a091a18cc07d01ad03e618c80f8878b0f541e243f787ee00f2010c021018600fa204c13109b9100e17480d687530ea40ab43fd808a065a1fcc2f706e20fc21fbc2b100710116022810c87db06e40ec43eb8372034a1f4c2e301a90f9e0dd872e82c706540b143e585d203521f1c2c7059609321e0c0490031020e3968082819f032406741f583ba07d2068c0c901a1033606480cc875b0f041d6439187820e421c2c3c107090f3e1fc83f6876b0fe41e7437b876a0dea1bcc3b506f1001e1f68006879b100c1e6437d88060df21b8c40b06e10a36205828c8793102c1e443b1881e0ec21d3c40f074d08ce204823286130ff418442c587d60b121e2c3e705890ece1f482c487630f8c162437187ca0b12119c3c50465063e1d9818e851b0ec40c7400786e2001a0f5c1eb05190436070810c81f3037c07c40eb81ba03aa104c1e70411053e071814e84eb07ac13a4737832a064c0ae4099813200621e9c3f105e90ebe165829686ff0fc41abc40b07a5020e166808304e90b260238250848f091c166425385ae1cda127c24f0592094a14ac40f075e063a149c3b506fd02de06f80b6851f0d5c0b0426385960b2414741f785960a3a0b0c293058e0a520afc1e503ed03ee0af819102c102de01380fa8167098c1708300801702dc00580b28e97069416c82b88733100c1cc47498212048a032c0650031056e0dd815a8e8f01f4043474585d20b323a1c04300951d060be81da880f055c20883ab880e0eaa0fcc1e503f11cc60df87308e7f05f40e9431581be0c54186428d81060a3413a43d5880e0f520f9c1dd03e51cf612e806e85730ae417b473b819206ac04580cc8e730be415cc1cd04830fdc1fc83bc847708ec15c824085170a2c1b9838a8e6f0be439ac36b0e6707441f74383880e0e0a1bac39105f20dd41fd4387870e103c1f7473185d201ac06c43a586ea0e921e1c409078503ee18c80fa87b7103c1ed43df87e20e56205839486e70dcc1ef472f82c604b60ca812c8747102c1d1472d83d207ac16643bf86ea0efa1cfc403073d0e76207839c8e5701f400c4729876e1c9e2078386881b10541c7c3f9071d0746207840c839f103420783b6830707440c181ce85fb032416c81a501990bee17e82b505f5) (ReplayFast.packedGroup 6 0x7a600681e703d2095c125409f8dbe027c38b426b809a092600681e704910936135821c807f0b5c01f424984ce093a120c14303a508ae0d98780844b0c941b14221899e1d34252421d864a0d22006c00d0166083a108c76506d60b6c237400d841a005c006836f0fb60872006c33d001a0cb4110804d00f201ec1084221867a003411081e50dc200cc03c812284430924396421d867a1fd419c800d05ae0cb439987650fbe0daa108c7db006a11fa091c211095100d61b787e4801b0cf400687f5006a0cb4091821d0976119c01081b30532131439a421d82460ce401a82d7067a0cb40f382d104b2118c2e187650e6a105414c838f019e0334026808907321302091c035067a0cb419c812308ce11741688220824700d419e832d036608743ed8734801b00d419e832d04da003421a82d106720884213400d806a0b5c19e832d03ce07a412e8339092e06c41b58413082a105c1cf838f077e048420e82e9049a013400684ad026a048a006c25d0672125c196803505ae06c41b58415071e048420e82e904da0cf40dc80d703b2079c00681e50682050c1158229018a00e201ac33d06de00d4112824104db1f8412e825f097509060f3800d03ca1e54192822b0e820fda112c22504ba12b201ac36f002612b412c84a9006a11fa112c36f085d088e026874e844306c439a821d85321e5210cc1a30399085e1e683f4842b09040e5403b870e0bd2009c013040e012c0a381d903b60fb40cf81b502ca0d7c010803b09261254250849b08c60674084814901920e8201dc1e703ca00ea109c2e90e59083e1078017802e021a107c0eb041a041c248420d8026012a01ac26b006908260d8873481ff0bdc17c87f3098100fe12e82f8807b0b5c3b0403b84d61c62010c02104120834105800d007605fc3f78763007900ee006803b028200fa039c1b9081d00863aa802100e612e415284b080f3051c3ac405588020dec02a402180e6083410581e7001a079410480ff007a01e410a8021043a084c10786f5038a1bba109c6f3038a1bb2010c20b041a0034010803d00e6079c1ad826d02c20a7207fc073041a079c10980ff0432083c10b421983ce079437e82190ded084e109821d80e6079c0f287f10e0d086e17182fe8427082403981e704261bd40f2820f0de5084e0e28213042b08540f38223042f0884382421583ca083c10c86fc842707941a38213041e1bb2109c1e70ddd0826039820903ce083c10e87008413079c0f280730df2085437b407380e60c9c1044211895a07b4258420983ca1bec10482110e1508260f3870280e7079c381800d041a082c01e830b03d2084c1a1833b00e60822109c1e50e16084437d420d8426083410d82168447079c0f286f6841b0834111834309a5088e106834303ce0794111820f04321b3a106c2250419134e0f381e50db10a7630b84d7053a134a111c6c904421b5210bc1e503ce088c37b421383ce079437d870304261b12106c1e703ca085c36686d3041a1b5a10bc1e703ca1b2c10b821f0e351b2e0f381e50e3e084c391403383ce079419282b1006608b2112c22503ce079436886c9042a1b2a368c21d041e1b42112c223044900d60f381e500691fd60f381e905d2017c12647f384ae1e5238cc3250451107620e825d08cd08960f381e5044a086c38c4795864a1e523b0c36f0ec106161b7836704821f0203dc03100f5048e0e6818502451ebe0d282d90e711cee045873b02d21eba3f8c20f0dfd11de23c847b02ce11da12ac2d704a91fbe03c81da8fdb0b3c16a819306fe0bd23f5c08b03560452181c2af0605101e0a4840684130824127417583621de201bc175006d062e0ce818a8fd30a6c2ef47df8362117239ac2d70e6a0bda260c61709820a6c25f461785420a9426742cb80a21f32033c05100cd0b1e0e0819684a30b1c165420984a20822309c2d1059e185a308c7df0c220a6c30947df854a0a8430e47d385ae1ce236cc6cd0fbe1b62399c7d30829095639982f883ef07dc12a47e7801e012a3f2c1a704a51f8e0fe831a8fc310d412c84308fbf0844369467185a20b3c351460f85a20b3c33845a18b4a1684276450585a20b3c2a045038a0a183c28147dd8fba164415186a88fbb0a9c14d85928fb70b44262c2cf09891f66239813708f51de616b877880f7051403d45f1835e17c234ec25d0d391f5e1c380cc822b0b6408a80cc8a0b097c12c85048b4304dc2d047d5826619aa3e9c3cf05f113c627885af026a13ba278c131026e13c23e8c2d9034a1f3e17c8387019d1f360d7876e8cdf097c12e866e8c1f0974307476d85b206943b642cb859609522b2c135026e159205ac2d5050d002600480b4847b042411e47cb80be028a3bec1bd0ef90a5e10282968ef70ba40dc877a8f2705241f3475d8c0617fc0b3860c8e1f06ac3ae43fd8302031a031c08500c60282090c1b1024107560da81d4813f047c387406580ca027c00c407184b601c21f3c109033a0a320b7c1b903ae07640b7814f02720ff20aec04d07cd056e0dd80ef03660b7c0ad879302b904160b3810482af05a40ab4791834e1e4206ec0dd01be04020eac17303a9101e04784068f871f0c1db47c981d604021f3c08906960cb41f341d3836a074a394c7290f191f1e09c81b703a51f163e2873c8e83050c3a047c5832a056a0d0c1a10f05)) (q (ReplayFast.packedGroup 6 0x89c05984d0844f089c1698282844f0a04113826485070a0c05984ca85070a0c1408227816607740ef86bb0d72089c35b4283859e09960ee81e304460f4413b426384720f241e94227844e0aca121c14703b1088e0f181e105b60ec2040c1e303be0202110c239061609e20f2c1e303be07920e4c2830f0902060be83b280fb0b8c157807d010e07241f482430101083e0fc86fe841b0f1413c41e98fce021a032c08500c907960be83dd051107261718300819b03240f181e1058a0e44066419183f6098c3ce4185834e04240cd830c824f06ec077812701ba06540b2815a82fb07840f1837082a706ec39b412d810a00ca040c0810599049609a8738807f0b4401f4011832204b2006c0110019048e008822080670044019406580220192034c01100d1045e008820e80c7004403140e380220832070c01103d1036600880d881bf00440f240ab802202aa04fc01102450066008801881330b4400ac199068d004600880990029004604c80df013e054c3788011083e037c23d809f022e0b8c13240df81c6027e04c809f065211ea04fc4590132037c0e1817d030a027c092813108ea037407081bb08ed027e22c82df030a05f40d2809901be07341db872703a21dcc1a0836b009a027c23a4185833611ca0bec313022d054e239847b01321f64098841f062a11d2071c1b901c504160cc8104822f0dbc24640998132054c0a28147016612341b7847a8133054c0a38145027e04bc23a847308f6068c0cd811701320edc0e4877d08ed026608b8153028a04fc23a84730212051c23d819b0446099c09781d102fa11e404c874d065a122412781fb0f96120c3a9848108861234154816b05a206120bec1170efa054a08bc153028a11640a3847b027e11d40d18473025e045c3d883b703a205f2111c3c102a6017c0268147028a04fc097847308b2088c3e187b08783054c0a3814508f50ebe0e8872705be0f04066437f85360ae20a9c0b3002204bc1d7813b084a050c215842302a6106c0d180df087e0dbc3d883b70e4e07443b98765023e1baa0a9c011085610940a98429037a038a0a9c01102a60dbc1bf41538212066c0d1801101be1ec41db81d1016610fc01e86eb0d7a054a1e0c75f0f090ebe008841e851f07ec147439f82620e7a1d1c169080d0e8616c872a80130024025439f83461eca1ccc1430e7d0e1e0d2820a842b085417b4223834a17c2092c38708e5037606e80ae81c3037c0708127024a0cb41114387825e005208bc0df0dd6045c08f86f100ea1b6a082c1a5020a1e321bfc313087d0046036801100950dee0cd834686b7066c17f4347834e0dbc3e940dd876e1c9c0e88340802b00540c080dc868704c40e343418ee61edc3b2431581be03840df8314867b0b5c1b5433b87121eea199c3a302a1005600a8086865300543ac808680cf0b64033409f865a027c08c81170db90c5602e812484d30d3c387421d84d208720abc34f02ad0c4e3aa8015055e021a06ec32701b90c36146877081c7038c070819682af05240ab40f981f2033217fc1a5026a0ca403342e18542097c17d42c385a209743d7429f811a0a8c08a429d80be0f92142c1bf00ba034a11ac235076109fe15182f684270b5410941cb86de072a021c19300861e02124c36f049109b614d827105ea09ae1bf827a80ab01541994249834e1de2119c08d0f41010e1ea838a801b010c00642218626048a109c2cf05ed0846193834880470b643eb82f4801b00340114065801a0192034c00d00d1083e00687a680c70034031420d801a1d6a0f4c00d0f0d079e006831483cb00343c440ab801a02aa091c00d06190066006801881ff059c3e040c3840a0eba019c00d0781005e00b80330c3e0a8c30e4033854e0a7c31040178abe158c14d856080271f7435586ad053e1652006c2e1041e1f6c00b800d056200cc1f782e1041e004c1b782d70539003601983ef001a0b84107801306de0b5c25f82cf05f207a407f4033802e00cc0f3801700260b8410781d1007a0d2c39380c305fa02243cf81a705ae033c026836f001a12fc16780ff07f60efc12484310422124a061c00d042609fc231403380660832010c0c306c500360068021042611ac170820f03ca119c12c81ed04ce1be2010c00d00260b84107802107de069c39382d70245008600b8021055a0b84107801306de0b5c3ed80fe8423004c0d382e1041e0dbc105c1370f61003610582e1041e09b400b8021055a0a64170820f00260dbc10982fb07e20d5c006846b08de0b3c138826b08cd0036170820f00260dbc010829905f60fbc0e88727002e0ab40d382d70192033c17e804d05fe0484027800d059e0842006c01305c2083c00b8021055a0dbc006822109321dac243421185c2083c009836f002e0084156829905f60fc41ab83c904220b0c264421185c2083c009836f0426005c01082ad034e0a6417d83ef03a2084401e831105ae079c0f28271050a0fe4195833307fe08cc0f6871c85ff008414c82e1041e004c1b782fb07e20d5c21c843d059e09c421a826b83da09e2091c26b019d004e009827f024612a213fc20d0066005a091c0130962082c010829905fe083c16784ad0246096411d827f06170f541e542ff855e005a170c2e10e590a763f982f8839706640b681ca84971db43a581190e6903fe17b829901fd) (ReplayFast.packedGroup 6 0x15e28b80a10a76009427e80c1017604c402b40098ed60022060c2cf0a8902ee050853b034e145c0cd81cd076e07441b5832d004a13f4174834704ae1d0c164804a81430094039c4fd02de142202bc7310a41009602b85210a2e00941cf853a804b01cc04d80250286142204dc1b507321422012c759004901ce02b85210366032409785290a2e04c429d850903a614c40a483e7067607543ac8531011613a202bc0570a52145c0ce812f040e14ec28480730a62059c06e809781e2027a039c2df036605dc093815b065a06541b5873d082a01341c7877280af015c29d82df036614a40cc81cd076e07441b5832d0e4e1dcc02680730a8e150c2a281f9012e04ec2844097843a1c4c0f6853e80e706642a182d1068e095c12c853f00d31e9404f4057805a04e4284402d836e0762012c4e9019614c400586e6801b0a641b1400386a6027a000c0b3000213440ee81e303c2132c106823f061609f2000c0010006083401682a9054e12f401282d70532015c05d800d08d206cc066808901160a3c251405780ae12f2016c02508a20a94226802d0882003405d805786de01a2016c451054a1134167802505ae0a6406481b3019a05f404483890ee60b940fd804d052209440918160804b00941538072804b114415184cc8007000400182d7004a00b40508056805b026c14d82d70eee00b41b78097098d026e16b809b06de00b413280a18192028204dc2d7012e130a012c00105ae00940af81dd0d6e0282012c1fb0135000e000802500060302034c1dd03be027c0fc81ff0e39000e03480bb06de0b5c14181f901ae000c22740d783ba077c15482a7054612f426681fb0ded030621b82a7083102ee25782a7089501a60a08445054e1212012c001053202ec0608069005a04b40bf802f004a026a060c0bb0182035421640c180020a64096802f014e031c0c0817f08f902ee1b781dd041d02d61928261016307e411440a183f207740f181e10dfe0bb417883b1048e0f4426181dd03c60b3c13e409b83ba077c0fc86f6812f07740f082d104ba08e410b82f880e70a6c22a406988760a6c21b405788da0a6c234402d89660a6c257400586d20dac1a5832d032100060398057000200b42368005098d00b602b800100e60b5c0ee84cd03f2089c36186bf06de0d7c0eb84b2800301cc000800d005a11a416b81dd03c60b3c22f8277044e0f640c3818d074a05440b2876308b500b600280c905ae089c261400581920b5c0ee81e303c20b44034400383ba078c0f081f90d8601a2000c0b100e6015c04d836f05ae07740f0800100060b4417983f1079208e2000c36f05ae0004001c0c1098500061b782d705a2097412c818900021064050844080030b5c1b78189060e00140018001060a0bdc12481e507e605ac1c18351080a0de4149802d012e02ea04dc07305ae07740f181e109560b442578277044e0f5c06483cd08c208dc173825d013610b2058c057016201cc05a82d703ba035c2578227055a07e435f40d780ae02c405a80d582fe029205ac4b302f6122a058c07306de0b5c02b80b506de0b5c060849d041a06240f2846902ce02c425140c183ba078c0e240b583ba078c0e284cc80e7015c03940a185ce026a039c0b309aa01cc05a84570166127c0b68169014212da05ac07301570594052c09f055a0d4c3d140a1894e06d40598399091d01ce0ee81f90de60d7c37d400d85ce01cc0dc800d01ad026e02f80d5009202aa02bc0b500ae083405981dd013602140fc822301921afc23880c1022d026e1e880b303ba078c13c84d080af02d402b82d503ba078c0ef8085041a130c13c83d107b60a2404481e303c2045c23280c90761015e05a805701360b540ee81e104ba0b44131409b88660b4404d842d02f6108204dc36f03ba078c21b827906ae0fc4109408185620892034c3b1078e08fa02cc09b014a00ca02bc0b500b20124042820d050e0b742348057014201a41f584a3095e0d3c1b7808085bb07740f181e104f20f5c1e682c5047e1192162c04900c90a1e04280b303ba078c0ef84d108e209e405083d1094e0f6c16d834f050d0836059828309a20b4c265405980b20834141c2cf0505083610683c707a207740f181e104f208fc261420d85ba03240f181e10761016616e80c9016607740f181e109a2132c169820c80af016402b40a1814202b402bc05700310a0609b810484cb1ddc234422783ba078c0f082cf04190716167827906ae0fc417b40b58166071422b80b5059e114205ac0b308ae077c0f18227069602d41ee835703ba09dc22842278166115c16a81dd03c6077c0f08227016a0f741b881f90d81089e11380b308ae0b540ee81e303c2114413b83d1076207e436142278166115c0ee836f069e0d942258449036a0754121844f03f20cfc1a2841904ba1c82056c059015906260f181e101920fe2040c2d503c6077c05a808106e6062420841e583c6078417b81e507de061c1d841c5838a089c046808f011211a425181bd080507960f181e1042a06241fc41c584ca0b5411381e303be0a241f083850502071423481d702ca02f20e2c2c5044e099425781df03c60b5414483e1070a02f40ee81c503f21adc37681e5068a0bbc37c42c5844e09940ef81e305aa0a241b983f305ee0a0e16884c28503077c0f182d505120f841c887ba84cb))) (q (q (ReplayFast.packedGroup 6 0x1d3404780610d21023e07b800901161d440c986a2811701cc3bd86a48017022c0b485c90746002c2e7408b80e61a9434585e1028e081c0ec864d0ce606d40ce808b0d31002e2e981b50732169a004c00906de002a043c19b03460d0a02ec34f0f55002e0f4811f001500ce0de8033001f003c043403380ba00ca030c1b9048607a2005c1e9001603dc1688141054605bc03085cd0baa171c04780bd0702064a030c2a305a2032404681b30456008c1c4838b04ae0d5c1d5806102d605dc3418677069e08ca0bbc357024a064c349416f81ee002c0a0816f0baa046c12b81510b4905be15182d1011a06cc11580230712095c1ab8151032618220b5c1930c89050616b85d70d0a1f7439d869504ce0544305400b81ee1d4409c82a3001607a40a3814103b60d7c371808f011a168a09cc073028e07540a085ab0bfa187409c860082af099c0a8406182ae045c030865682af01843304151864e05140bb834903ce1f22069c1fd016102de02680b6815b0cb40a9407185aa09fa009c78d0c7100260098009007e0fec1df80d701ee070c036800705a2097404d811b0c65002600982d101ee01c400482a304920d3c056852506ce0fec1df81a70e6a0cb4124834b05ae14340ab810d0f62085428d812f02ca054c28040ad85a20a8c1b383f106ae027c18e80a90336064c31940a9834e1cd4196824906960b5c1758215057205940978363049a0aca004c071004a0024153868c8013069c16b82d106ce0fec1df8635021a066c32e821500ee0022038c2d702da069c1688199042a0a9c15482a305321acc014c029013d004e00981e8806706f401980d2805b099c04f831d004f0cd41a4401385a203dc01382d700260a8c17b83ef03a200b43a38284806702b40548032805b00b416881690e9a01dc2e64013805a01c401682d105d601dc34a80130fd5009e07b8151004e047e3a3829c804f0b5c1688027054605a417b83f106ae064c2ea402785d6175c009866b04ce06cc16887350f9a0cb408f804d0232093c04f802703fa0964350415185a203dc0a381d907da05040ea819f00161b940a8829f011e168a0a8c14703b2067c0ed815102820a9c30e415185a21c3439a8361065a05420b4c1b3053d058e0a381d482bf0ae410a816b02bd05860b685fa82bf14b409b863a82b7066c0cc8630817b05a405e415783360664286413f827a0fb2030c13f00c104a612e809a805b04fc01640b782760cdc3da40618672084409f8061016d01de09f809f066e0c7407a812900ee0d22077c0ef02c61cf20aac13f013e0cdc18e815184ce0d2209cc2d9027102de13380b682730a9c39d412784b20974288412583621e4a050c2030141048616a812082470a6c1094117835a045a090c2cf04d903e60d280f882370a8c3f64117811e055a078c0890199022e0d780c907c6022c0a4816907120e2c206828d075603c2061c0c3013d009e13387110e2a0514013400183e207bc000411185a20b3c2cc410d834604c43d840ff82260f7c17a40f785ca021c3a38273013e000c14b40f182360552072c19d022500ee16c803b00cd037609a821881b704bc15c4021855a00843cf407f84ba01fa06cc2d90f9d035e0d381ca819b08141a981608197097c34e40bb8332049204ec19901fd00660538018812f0b3c16885de81070aac1004019813a0062002c261000901fe16c837500cd01ce00381e900e600943ac8767036e05ec1a283030b5617ac31085f507421862007c00f00fe0432039c00700cb06e4174831901b1001e0598006801305ac0b6867a800f001c35680250d1e00242f38653026e019433a83390106001c01286530d5a04dc04f807303d1020e0d2819907260e5439383b90ee6071c02681670d361dac3104073863a0444072862100df04ec078877480cb194c08481370f7a0e3409040098e62069c012868f0cea194c032859f02da1e643c14007800e0dbc004405785a20a940f682f5042e08ea004c0250d4a191c12e80570bae0e8433582d905a20ce404f86a9001201bc1e383c90e4e0fc43b982f5009a0a943d486a080af1a94012825d05ae0194004c6a905a21f7417a83f107920d5c3d64007801207a40128065000e026419c8057025e04dc32685bd0bd609743e8804d012e04a202bc339034e0b5c02b825704ba097c32685e10d621ec41db8727019e0134034405786f601ca003c2d7000e015c168825d0105015e02b85e0810702ec1bd85bc80cb0ba4032874307ca011c04140b58e120d143784099859e0b4435a40738c9a026431a400980120094352825d007e0fc41e4806f813e1aa411d81ed0d4201ae158802983fa02d2004c0250d4a164c01f860b07de00a419c813b00e6175c035800901b500a6012825d0b2600fc1fa837d05a2001c335802900de06c4350804d04a6098419680688183039c074800081771f443d78051033618aa02bc64d06b619ca003c0570c5604d43234001800e0002038c7310bad00060008308800f00040034029805201c2050c31f01ee0c6a04dc13706f501ce39381d107c60d04077869480af04dc3ea4025816600942a3836f0a76015c039407d8eee1d0c3a383ea80af151c012836f0a76015c274817b0a11015e2a380250a520dbc29d854505ae0a9c39d809b0a61009601284fd00ae0b5c2a3807d0435015e02b80b30a8d) (ReplayFast.packedGroup 6 0xef43cf83cf03fe049c17c4037805e066400682d9010a00d4168805b000a0164034810f0c7a00dc3144069801a0b6401a82d101920a6c091827107de0fc41ab8235024101660cc82d9010a0b4409382f90fa21ebc1f783fb009a04bc39383bf05fa02bc044816500b2043c31e85e90f8a18a202cc127024100d602d8035000e00bc0cc8069001900d6002800d05b200bc0cc805b0a260bfc31381a5010a18ec00a83ef0246192a00ac179002a0eba017c05b001a069416c80050c621434168825d0fa20be402683ef0e4e074417e833d007a0224196834b005e030c003402f801a0b64002863105a2016c286825d05f20fbc39382fd00fe01840e881a5012a035c31780d5002b03d404f400d85ae001409485b9001a13bc12e85b103320b4417c83fb077e027406e85b30b5e05e40d3801504aa00d409780ac801b04a400285b9001a16f415681290b760124096809b003200bc2db8083018d003609485b10b7604b4091809b005e0fec2db83bf0562027402c85b2800b001404b800c800b003400280ab83020292002c05b0252168400680050156060c1de83cf007e13b2018c03107f9029e16b814081370b4412c81ed054a026c1f882f3057a0aec110409b87920d5c160408386b2020a002c00d000a025e0cd8069855a0b6404f80a502ca03c407c4005801a04a403482ad012e13e40d3820b05ae026c1db811703a20012034c129001a04b401780a7055a031c0c085a6805709c414d826b0245006e05c806d0dfe1ba409680e901ce006c01786c700560ddc1e181f503e6087c090400d801a01b4003813702520b5c0cd8147034a0e1c16183b7077a1c9c0e883cf019e048c170804d0d5e042c3b282fb065a095c034414780da001c16b8097026e066c0d3809b057209743f4400d80b6001c16b819b028e069428281570f36045402a852f0a3e05e404f831d01ea0d5400680d482af069428285410f36045404f829b0a5a147407a80d4828f141409484f309f6069c08d829b09ea0ae439a824902f204bc27880ad815a168208ac1a5033604340a3824a80ab0694064812304e20a6c1f783b104961db439a8249022a08bc118801d062201520a3c10b076d00de01b85e88283069c10a413984de09c416682e5000d04c6168807e815b0d2c05640c18292063c3c6405380a60c4419780c082171c9c0e880d783921eea042c16701ad018e0df8063010a012c085840a82530b140514125872a044a08dc74d039e027208bc25f04b213e2087c64b00fe1452043c10d0776021a083c6450536191a07ec001047503be3cd86928027004c32340e38d4a0a6c35140d7812a03e206ac7350ef21dbc0ae8114817b155414d855681530a6c2cc407b82661d22002c0050bb501d6005859280c3017c2e082d900c201d432b807b0cba01e428d80a90cb20b4412e82f50536196a054c0750cae018403d865d00be02a42e0407b80c201d406a865680eb0dbc03d865d00ea195c02f85c100c2196c09180a987de1c9c3c681710ca901ee03a865701aa018203ac62300c203ac03a851b020e17ba03ac19b00be170409b82c30cb1015e12c805680c3002c2b9405f8152018403c80750152018402f826700f617e2054c0610147012c0428743008e028c13a874480c301d4030800b0b01026614d82a10d3d01d604c82c500e9026608f8074810f066c098810e80eb01d428d80750a1a0dbc1cf407580ea188c32c860f025101d61b78135016a09741cf8630808704d42044033829206a41f383a8801f003c05c8086801f003c013c14703b6027c1ae8026801f055408f80330382003a019c16300ee00cc0ab860c8067055c019801f008605b42ff4043813e0c74021802784ce009a021c1a700ea0d1419f80990b7e194432782d30086038c3294099825e066c0e383b9072a04ac0c5865e811706cc39381d10ee61eec02680890ed60db4045408f8bfe0524301408d812a05643c6408b837603ba043c05b003d01c6022840a80b7099c04f805b025901660bc8059018d01760a48268803f02cc00f8207003e01742ac81b90732158a02ec5710afa007c2c480c900ba163409283890f1a03dc2cf405d8482158a00fc01f02aa07a200fc57d0b2a166c00f805d0b1a15c42c4819b02ce05240438333077101762ca8571021204c404f8033063a0d542ce84eb0f7a0e6c07083b50f2e165c3f180f30ac5007e2ca8559003e16342b880c90b1204c40b381490309007e0f4826702a2158a005c00b059e0ad400480f700ba026404f80610d1207e4338831d02b6035c0b6836f0f220ef41d1832d079e1a5c3bf803306aa095c282825f0d5e1f8c3dc87a501e6007a02ec00b059e0adc00480f70d12026404b82a3011a08ac0d9828b0e4e0d3c1db869701ae1d44338400b80160dbc00480f700ba022c04f81f9063a018434086a30326046c1e88257074e045c348803301be14dc06583350f72181c1a480fd0fc50176005836f001201c4151805d0ea2174c35181b30085017602e85c90bbe173c0c98117075a0f6202ec08d045606cc047868900ba19e2047c38b07560e241ab8193022e1a5a038c36f001203dc09c86a48017002c0d382d7001203dc04f831d02b601c415180a9057208540af812f02ca058407987c880e3002407b80730d6a0a9c054400b801203dc005808b00e20fbc1f881d106ae)) (q (ReplayFast.packedGroup 6 0x2002c14f058d000e0058037000601b40f44003805e002401b8005002e00dc002800700061e6c27187c709b5005e39884d8800f00dc00380f70049001e01b84e509ce000c270811b09c6069c0cc82d7000a0b3c14d80a704920ae439a8165069604bc196815309b500160058037000e15e40028065000e00bc01b84df0046001402f80070aea06640d382cf05ae000c14d85650571001e00580068013005c0124007800a0194002805f003a00dc0368017000e06c416b8021001200d401d8568801300840018199026a00e4004401d800a0194017801d0047005c039401d83620b5c002805f000600ac01b84e50086066400184e700420dfa004c003034602ea002c02f003a002400180050016152a004c01d004600dc001800b0aa60024013803f007704cc084819d024a0fc2011c01d006e002c26c401d802e000c00582d9019201cc01b8021036600ec01e85770af2111c12e803f053609c404f825304aa036401183f107f20c3c195834d003a013c04883c901f900f6001800b004204c405482ca8077000c00580210366005c03984e709be1384091829b04120fc43b784dd023204741ca80e48013002c00440398572097405440378006001201ac017000e000c09182f90a720974351402f800600aa013c003000a152200bc003000a03da004c003000a159c2c1854d07421382001c36f0006005c02f8009004e002c0318580802f005c004800306de171a014c19b0ed1005e1b780030012002c16c86810b021a0c02b80310cfd0026004800b0006005c2a6813f005d00260058003002e002407b85830b0e06cc12e82d10b0a0a6c01d802300c2025409e81d50afd005e00187bf00c2005c013817b0099005e001802702f61402004c003004e1384004852680270c8c0c080f301be011c07d80c5020500360ce81330479000e0018017004e002c01b836f01ee001c2c780550b21000e0068017004e027c0318337005200c4001800706de19c416b80cb01320bd41f78727002600e402b85d1006a181201cc5d30c0e00d605b87728027032c33880130ba9000e04f82ad05ca000c102874303ed004e0d9869f0132012401183ef012a18240098692806301ac04f4029804e00d416b803d005200e200dc17901be1e2a00bc207001b0dbc00b800d0062009c16b809f03f219a400586670aea097402b866500360484003400d802e014c005800d06de15a2006c36f002e014c0fc809f00620b5c0068645020e0a9400d8640801b190c12e86710c8a009c17a83f106ae0034025405386de014c08480310266067400b8671001603dc2c782d70fba097407f405386de00c400b8027013e014c05182d7063a174c2ea80570ba20ac413080d280a70424099819d00ce04941c44017802e002c018802700a603dc2bb857900e6015612e812080a7005c0188027003205ec0bf866f014a17cc0908072802f1d040058031004e013407b802100e6014c12e8017024215b200bc25d05aa0bac0ce81330212044c1cd83cf002e0bd2029c00b0ab901363bb817f00320294281861100e6184c01d81210b51012616a825f05420bd2018c0270062002c02480a3006d0126013807c8063009c16b800b006200dc04f831d006a00f402381c10fce01c2023c17901be0d8a01ec00b006e009c158803986de14dc02b8534806f009c1b784e48063002c01382eb013e07e418e803709be136407b84dd035e01cc0ce810900620384271817304820d541b182b3014200e43dc403782fe00640bd80a500e6141c2818120806b009c1b7853880630324060402d829206ac0464027804e0dbc02d800b005a05142ad402b804e05540188005001600d4015879b0b16099c0a8855a806b00c40d98005019203dc00580350af6161c22981990ade04340848087076e1c9c0e8829505fa1dcc01e8765029a052c00e8052806b0014018800b006a15dc2b58021022900d601882d9000a002c03682d1006e045401a819900aa15b201bc2d100620b64002800b00da01840cc80550af100d603081150acd00c60188207000a00d4005854b000a002c01a855305a203dc2ab803102c6153c05e834f02e900d63bd8031800a00c400580350a9615342a880f70aae046c03b854e806b00c4002800b01ee155c2a982d10a9a15440cc81a305aa00b405e80da8063001408f402f80be153200dc321003500ae07b80748043044400f401580c2197a005c0b900150016002817f002a1d6409787630032140c05a401982fe02041588325013e1d6418b83450161005603c8004802704ec045400d808e04e413d4005800a04a400685b505b2190c168805b0a1e097417c83ef0e4e01fc31281b304a609543dd8773002a0cb41a58089009a030c009400d801a001402d8019000e07e404f80a505ae0c740c0801b0c0a015c304401b86a60ab40ff80210459006602d800d05a2001409482d5003200ac29c825d00fe0be433483ef003603ba015c2d10055006616a84f70baa097414d80570ba20ac41308724801b001400680190d2205e405280050d4a04a42e985370ce21a8c071812305960fbc333801b8366005200cc00d000a04a42e9879b000e00140558606801b0014024800d055a00640188606801b00140fc80eb0d02006c352400580b6003416c8005005e066401a82d1006e001c04f80a506a6059407c80af0112) (q (ReplayFast.packedGroup 4 0x140004007800a02e40f440038006007a002c003001d00060008073055a029404f80bf019900063ab80030002001429580070cfa1efc343809f00c618dc07585cb00161d7439481a0800b00143df8000800b000c000800900c603ac04f831d001616b400180050c05002e18e806e80130004003c1790376027c19b80f5063a0d5400d8047002203ec18d81eb04890016001834f00ba00b40b2875d01da04ec08040018eae000400a8001000a000c3ac81430bfd001609480010006172c29586870f1e0e241ca8135005218da000c1290166000c00280070002171404f80eb0c5a0a0433180130bed001600180070002070c29180450009001e05980030002001c00485e30bca16fc095803107360afc2ee4009800604d43c7810507120e54075809f0012004c095863e8013000c09585ec800f000c00084ff0192027c0758519000e14cc04a834f02ce00ca003c0030026142a000c00102f6001c05980030bed001e0b8814f008a065c0cf80b3000605ec0b880070032187c30d808f0bda1854169825b0019001e001850a800302cc0004005855e027c18e80470009000600182db096a1764353853d0cda1aac06481b300a209c4169804b008219240ce813302121cbc089814d02960e4c1cb8727073a0ec41ea80d100f608bc13e80930662) (ReplayFast.packedGroup 0 0x5980070006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12789 : (runProg 5 (evenMask 217) (s12789,get4 s12789 0) p12789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h63 h78 h80 h103 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u120 (R u118 Z2762 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2774 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2775 118) 120) 126)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have good : Claims4 f s12789 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1800,Z3825,(R Z5357 u20 20)⟩,⟨(R u74 (R u65 Z441 65) 74),Z2189,(R Z4274 u20 20),(R (R Z5599 u90 90) u102 102)⟩,⟨Z1037,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R Z4786 u20 20) u90 90),(R (R Z7453 u16 16) u80 80)⟩,⟨(R u124 Z1459 124),Z3433,(R Z4980 u90 90),(R u124 Z1459 124)⟩⟩,⟨⟨(R u65 Z116 65),Z1832,(R Z3987 u20 20),(R Z5403 u20 20)⟩,⟨Z544,Z2247,Z4476,Z5711⟩,⟨Z1170,(R u124 Z2662 124),Z4820,Z7744⟩,⟨(R u29 Z1554 29),Z3563,(R (R Z5193 u20 20) u86 86),(R u29 Z1554 29)⟩⟩,⟨⟨Z194,(R (R Z1950 u6 6) u54 54),Z4055,(R Z5454 u86 86)⟩,⟨(R u74 Z595 74),(R u45 Z2306 45),Z4568,Z6561⟩,⟨Z1244,(R u120 Z2873 120),(R (R Z4869 u102 102) u106 106),Z1244⟩,⟨(R Z1604 u127 127),Z3620,(R Z5222 u90 90),(R Z1604 u127 127)⟩⟩,⟨⟨(R u103 Z336 103),(R u120 (R u103 Z2062 103) 120),Z4211,Z5521⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u103 Z2410 103) 109),(R Z4738 u90 90),Z7129⟩,⟨Z1411,(R u124 Z3098 124),(R Z4946 u20 20),Z1411⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3724,(R Z5279 u102 102),(R u49 (R u1 Z1678 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1815,Z3868,(R (R Z5366 u20 20) u106 106)⟩,⟨Z512,Z2211,(R Z4290 u20 20),(R (R (R Z5618 u90 90) u102 102) u106 106)⟩,⟨(R u29 Z1044 29),(R u49 Z2505 49),(R Z4793 u20 20),(R (R (R Z7467 u16 16) u80 80) u128 128)⟩,⟨(R u29 Z1475 29),Z3462,(R Z4986 u90 90),(R u29 Z1475 29)⟩⟩,⟨⟨Z159,Z1865,Z4002,(R (R Z5424 u86 86) u106 106)⟩,⟨Z550,Z2260,Z4516,(R Z5732 u106 106)⟩,⟨Z1197,(R u120 Z2673 120),(R Z4832 u90 90),Z1197⟩,⟨(R u29 Z1564 29),Z3574,(R (R Z5201 u20 20) u106 106),(R u29 Z1564 29)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R u103 Z2023 103),Z4075,(R Z5459 u86 86)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2319 109),(R Z4600 u102 102),Z6839⟩,⟨(R u29 Z1255 29),(R (R u120 Z2891 120) u128 128),(R Z4922 u86 86),(R u29 Z1255 29)⟩,⟨Z1628,Z3672,(R (R Z5238 u90 90) u102 102),Z1628⟩⟩,⟨⟨(R u103 Z344 103),(R u120 Z2073 120),(R Z4227 u106 106),(R Z5535 u106 106)⟩,⟨Z901,(R u109 (R u103 Z2423 103) 109),Z4745,(R (R (R Z7410 u16 16) u80 80) u128 128)⟩,⟨Z1416,(R u63 (R Z3234 u61 61) 63),(R Z4955 u86 86),Z1416⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3738,(R (R (R Z5320 u20 20) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1821,Z3883,(R (R Z5375 u20 20) u106 106)⟩,⟨Z525,Z2237,(R Z4296 u20 20),(R Z5654 u102 102)⟩,⟨(R (R Z1118 u6 6) u54 54),(R u49 Z2586 49),(R Z4803 u86 86),(R Z7611 u128 128)⟩,⟨(R u93 Z1489 93),Z3467,(R Z5005 u106 106),(R u93 Z1489 93)⟩⟩,⟨⟨Z184,(R u45 Z1880 45),Z4012,(R (R (R Z5434 u86 86) u90 90) u102 102)⟩,⟨Z557,(R u124 Z2288 124),(R Z4528 u106 106),(R Z5755 u102 102)⟩,⟨Z1203,(R u63 Z2805 63),Z4843,Z1203⟩,⟨(R u63 (R u29 Z1568 29) 63),Z3591,(R (R Z5209 u86 86) u90 90),(R u63 (R u29 Z1568 29) 63)⟩⟩,⟨⟨Z308,(R u103 Z2027 103),(R Z4095 u106 106),(R (R Z5489 u86 86) u106 106)⟩,⟨Z750,(R u45 Z2331 45),(R Z4655 u106 106),Z6848⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z3023 u60 60),Z4926,(R (R Z1330 u10 10) u58 58)⟩,⟨(R Z1632 u16 16),Z3707,Z5258,(R Z1632 u16 16)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R u45 Z2084 45),Z4235,(R (R Z5552 u102 102) u106 106)⟩,⟨Z969,Z2452,Z4770,(R (R (R Z7433 u16 16) u80 80) u128 128)⟩,⟨Z1445,Z3325,(R Z4961 u86 86),Z1445⟩,⟨Z1730,Z3759,(R Z5329 u20 20),Z1730⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1826,Z3975,(R (R Z5384 u20 20) u102 102)⟩,⟨Z539,Z2242,(R Z4396 u106 106),(R Z5674 u102 102)⟩,⟨Z1158,(R u113 Z2617 113),(R Z4808 u86 86),Z7733⟩,⟨(R u29 Z1501 29),Z3531,(R (R Z5022 u102 102) u106 106),(R u29 Z1501 29)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1946 u6 6),(R Z4024 u106 106),(R Z5443 u86 86)⟩,⟨Z565,(R u45 Z2299 45),Z4536,(R (R Z6313 u16 16) u80 80)⟩,⟨Z1232,(R u120 (R u103 Z2823 103) 120),(R Z4852 u106 106),Z1232⟩,⟨(R u93 Z1582 93),Z3615,(R (R Z5213 u86 86) u102 102),(R u93 Z1582 93)⟩⟩,⟨⟨Z331,Z2041,(R Z4190 u20 20),(R (R Z5512 u90 90) u102 102)⟩,⟨(R (R Z774 u77 77) u80 80),(R u45 Z2386 45),Z4734,Z6863⟩,⟨Z1386,(R u124 (R u122 Z3082 122) 124),Z4932,Z1386⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z3715,Z5263,(R (R (R Z1656 u80 80) u94 94) u128 128)⟩⟩,⟨⟨Z398,(R Z2158 u10 10),(R Z4266 u20 20),(R (R Z5589 u90 90) u102 102)⟩,⟨Z985,(R Z2459 u16 16),(R Z4775 u102 102),(R (R Z7445 u16 16) u80 80)⟩,⟨(R u124 Z1449 124),Z3359,(R Z4972 u106 106),(R u124 Z1449 124)⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),Z3763,(R (R Z5341 u20 20) u90 90),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1801,Z3830,(R Z5358 u20 20)⟩,⟨(R u65 Z447 65),Z2199,(R (R Z4278 u20 20) u102 102),(R (R Z5601 u90 90) u106 106)⟩,⟨Z1039,(R (R (R Z2487 u80 80) u110 110) u128 128),(R Z4789 u20 20),(R (R Z7454 u16 16) u80 80)⟩,⟨(R u29 Z1468 29),Z3434,(R (R Z4982 u90 90) u102 102),(R u29 Z1468 29)⟩⟩,⟨⟨(R u65 Z125 65),Z1833,(R Z3990 u86 86),(R (R Z5418 u86 86) u90 90)⟩,⟨Z545,Z2249,(R Z4487 u106 106),(R (R Z5718 u102 102) u106 106)⟩,⟨Z1172,(R u124 Z2663 124),Z4821,Z7769⟩,⟨(R u29 Z1555 29),Z3564,(R Z5196 u20 20),(R u29 Z1555 29)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u103 Z2007 103),(R Z4058 u20 20),(R (R Z5455 u86 86) u102 102)⟩,⟨Z599,(R u45 Z2310 45),(R (R Z4595 u102 102) u106 106),(R Z6565 u128 128)⟩,⟨(R u120 Z1245 120),(R u120 (R u118 Z2878 118) 120),(R Z4870 u102 102),(R u120 Z1245 120)⟩,⟨Z1606,Z3633,Z5225,Z1606⟩⟩,⟨⟨Z340,(R u120 (R u103 Z2064 103) 120),Z4216,Z5527⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2412 109),Z4739,(R (R Z7300 u16 16) u80 80)⟩,⟨Z1412,(R (R u124 Z3103 124) u128 128),(R Z4947 u20 20),Z1412⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3733,(R Z5280 u102 102),(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1818,Z3875,(R Z5367 u20 20)⟩,⟨Z518,Z2212,(R Z4291 u20 20),(R (R Z5619 u90 90) u102 102)⟩,⟨(R u93 Z1082 93),(R u113 Z2513 113),(R Z4794 u20 20),(R (R Z7468 u16 16) u80 80)⟩,⟨(R u29 Z1477 29),Z3463,Z4991,(R u29 Z1477 29)⟩⟩,⟨⟨(R Z162 u20 20),Z1867,Z4006,(R Z5425 u86 86)⟩,⟨Z551,Z2277,(R Z4519 u102 102),(R Z5733 u106 106)⟩,⟨Z1199,(R u49 Z2693 49),(R Z4833 u90 90),Z1199⟩,⟨(R u29 Z1565 29),Z3575,(R Z5202 u20 20),(R u29 Z1565 29)⟩⟩,⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R u103 Z2024 103),Z4079,(R (R (R Z5474 u86 86) u102 102) u106 106)⟩,⟨Z724,(R u109 Z2322 109),(R Z4603 u102 102),Z6840⟩,⟨(R u29 Z1260 29),Z2999,Z4923,(R u29 Z1260 29)⟩,⟨(R Z1629 u16 16),Z3674,(R Z5242 u90 90),(R Z1629 u16 16)⟩⟩,⟨⟨(R u103 Z346 103),(R u120 Z2075 120),(R Z4228 u106 106),Z5536⟩,⟨(R (R (R (R Z934 u66 66) u86 86) u90 90) u114 114),Z2435,Z4746,(R (R (R Z7422 u16 16) u80 80) u128 128)⟩,⟨Z1419,(R u63 (R Z3235 u61 61) 63),(R (R Z4957 u86 86) u102 102),Z1419⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3741,(R (R Z5321 u20 20) u86 86),(R u113 (R u65 Z1705 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1822,Z3884,(R Z5376 u20 20)⟩,⟨Z530,Z2239,(R Z4332 u86 86),(R Z5656 u106 106)⟩,⟨(R (R Z1119 u6 6) u54 54),(R u113 Z2612 113),(R (R Z4804 u86 86) u102 102),(R Z7651 u128 128)⟩,⟨(R u93 Z1490 93),Z3527,Z5006,(R u93 Z1490 93)⟩⟩,⟨⟨Z185,(R Z1894 u39 39),(R Z4015 u102 102),(R (R (R Z5436 u86 86) u90 90) u106 106)⟩,⟨Z561,(R Z2290 u106 106),Z4531,(R Z5768 u106 106)⟩,⟨Z1204,(R (R Z2810 u39 39) u56 56),Z4844,Z1204⟩,⟨(R u63 (R u29 Z1569 29) 63),Z3595,(R Z5210 u86 86),(R u63 (R u29 Z1569 29) 63)⟩⟩,⟨⟨Z314,(R u103 Z2028 103),Z4097,(R Z5494 u86 86)⟩,⟨(R (R Z771 u77 77) u80 80),(R u45 Z2334 45),(R Z4656 u106 106),Z6849⟩,⟨Z1375,(R u124 Z3033 124),(R Z4928 u102 102),Z1375⟩,⟨(R (R Z1653 u80 80) u94 94),Z3708,(R Z5259 u102 102),(R (R Z1653 u80 80) u94 94)⟩⟩,⟨⟨(R u70 Z380 70),(R u109 Z2122 109),(R (R Z4254 u20 20) u86 86),(R Z5553 u102 102)⟩,⟨Z971,Z2456,(R Z4771 u90 90),(R (R Z7434 u16 16) u80 80)⟩,⟨(R u124 Z1446 124),Z3333,(R Z4966 u90 90),(R u124 Z1446 124)⟩,⟨Z1735,Z3760,(R (R Z5333 u20 20) u106 106),Z1735⟩⟩⟩,⟨⟨⟨Z88,Z1827,Z3982,(R (R Z5385 u20 20) u102 102)⟩,⟨Z541,Z2243,(R Z4432 u90 90),Z5693⟩,⟨Z1161,Z2626,(R Z4813 u90 90),Z7734⟩,⟨(R u29 Z1502 29),Z3533,(R Z5024 u102 102),(R u29 Z1502 29)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1947 u6 6) u54 54),Z4027,(R (R Z5445 u86 86) u102 102)⟩,⟨(R (R Z587 u10 10) u16 16),(R u45 Z2302 45),(R Z4556 u102 102),(R (R Z6321 u16 16) u80 80)⟩,⟨(R u120 Z1234 120),(R u120 (R u118 Z2867 118) 120),Z4853,(R u120 Z1234 120)⟩,⟨(R u93 Z1590 93),Z3617,(R (R Z5215 u86 86) u106 106),(R u93 Z1590 93)⟩⟩,⟨⟨(R u103 Z333 103),Z2043,(R Z4191 u20 20),(R (R Z5514 u90 90) u106 106)⟩,⟨(R Z776 u77 77),(R u63 (R u45 Z2394 45) 63),(R Z4735 u20 20),(R (R (R Z7081 u16 16) u80 80) u128 128)⟩,⟨Z1407,(R u124 Z3087 124),(R Z4941 u20 20),Z1407⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z3716,(R Z5268 u102 102),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2159 u10 10) u58 58),(R Z4270 u20 20),(R Z5592 u90 90)⟩,⟨Z986,(R Z2460 u16 16),(R Z4777 u106 106),(R (R Z7446 u16 16) u80 80)⟩,⟨Z1456,Z3390,Z4973,Z1456⟩,⟨(R u103 Z1796 103),Z3764,(R (R (R Z5343 u20 20) u90 90) u102 102),(R u103 Z1796 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u103 Z1808 103),Z3857,(R Z5363 u20 20)⟩,⟨(R u78 (R u74 Z486 74) 78),Z2209,(R (R Z4287 u20 20) u106 106),(R Z5602 u90 90)⟩,⟨Z1040,(R u49 Z2497 49),(R (R Z4790 u20 20) u102 102),(R (R Z7455 u16 16) u80 80)⟩,⟨(R u29 Z1470 29),Z3439,(R (R Z4984 u90 90) u106 106),(R u29 Z1470 29)⟩⟩,⟨⟨(R u65 Z129 65),Z1836,Z3994,(R Z5420 u86 86)⟩,⟨Z546,Z2253,(R Z4488 u106 106),(R Z5719 u102 102)⟩,⟨Z1195,(R u124 (R u120 Z2671 120) 124),(R Z4826 u90 90),(R Z7802 u128 128)⟩,⟨(R u29 Z1556 29),Z3570,(R Z5197 u20 20),(R u29 Z1556 29)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u103 Z2016 103),(R Z4059 u20 20),(R (R Z5457 u86 86) u106 106)⟩,⟨Z600,(R (R u45 Z2312 45) u61 61),(R (R Z4596 u102 102) u106 106),(R (R Z6786 u16 16) u80 80)⟩,⟨(R u120 Z1246 120),(R u120 (R u118 Z2882 118) 120),(R Z4883 u106 106),(R u120 Z1246 120)⟩,⟨Z1624,Z3663,Z5230,Z1624⟩⟩,⟨⟨(R u103 Z341 103),(R u103 Z2065 103),(R Z4219 u102 102),Z5532⟩,⟨Z883,(R u109 (R u103 Z2419 103) 109),Z4740,(R (R (R Z7306 u16 16) u80 80) u128 128)⟩,⟨Z1413,(R u63 Z3216 63),(R Z4952 u86 86),Z1413⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3735,(R Z5293 u106 106),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1819,Z3880,(R Z5368 u20 20)⟩,⟨Z519,Z2219,(R Z4294 u20 20),(R (R Z5632 u90 90) u106 106)⟩,⟨(R (R Z1091 u86 86) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R (R Z4800 u86 86) u90 90),(R (R (R Z7473 u16 16) u80 80) u128 128)⟩,⟨(R u29 Z1478 29),Z3464,Z4997,(R u29 Z1478 29)⟩⟩,⟨⟨(R Z164 u20 20),Z1868,Z4007,(R Z5426 u86 86)⟩,⟨Z555,(R u124 Z2278 124),(R Z4520 u102 102),Z5738⟩,⟨Z1200,Z2787,(R Z4840 u102 102),Z1200⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3579,(R Z5203 u20 20),(R u63 (R u29 Z1566 29) 63)⟩⟩,⟨⟨Z300,(R u103 Z2025 103),Z4083,(R (R Z5475 u86 86) u102 102)⟩,⟨(R Z747 u16 16),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z4651 u106 106),Z6841⟩,⟨(R u29 Z1261 29),(R u63 Z3011 63),(R Z4924 u90 90),(R u29 Z1261 29)⟩,⟨(R Z1630 u16 16),Z3675,Z5247,(R Z1630 u16 16)⟩⟩,⟨⟨Z353,(R u120 Z2076 120),Z4231,Z5537⟩,⟨Z936,Z2447,(R Z4768 u20 20),(R (R Z7424 u16 16) u80 80)⟩,⟨Z1425,(R u63 (R Z3237 u61 61) 63),(R (R Z4959 u86 86) u106 106),Z1425⟩,⟨Z1723,Z3756,(R (R Z5322 u20 20) u86 86),Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1823,Z3885,(R Z5377 u20 20)⟩,⟨Z531,Z2240,Z4384,Z5657⟩,⟨(R (R Z1121 u6 6) u54 54),(R u113 Z2614 113),(R (R Z4806 u86 86) u106 106),(R Z7666 u128 128)⟩,⟨(R u93 Z1493 93),Z3528,Z5007,(R u93 Z1493 93)⟩⟩,⟨⟨Z186,Z1925,(R Z4016 u102 102),(R (R Z5437 u86 86) u90 90)⟩,⟨Z562,(R u45 Z2297 45),Z4533,(R (R Z5796 u102 102) u106 106)⟩,⟨Z1209,(R u120 (R u103 Z2819 103) 120),Z4849,Z1209⟩,⟨(R u93 Z1580 93),Z3613,(R Z5211 u86 86),(R u93 Z1580 93)⟩⟩,⟨⟨(R Z323 u39 39),(R u103 Z2029 103),Z4099,(R Z5509 u90 90)⟩,⟨(R (R Z772 u77 77) u80 80),(R u45 Z2383 45),Z4675,Z6850⟩,⟨Z1381,(R u124 Z3034 124),(R Z4930 u106 106),Z1381⟩,⟨(R (R Z1654 u94 94) u128 128),Z3710,(R Z5261 u106 106),(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z2133 u106 106) u121 121),(R Z4258 u20 20),Z5572⟩,⟨Z980,(R Z2457 u16 16),Z4772,(R (R Z7435 u16 16) u80 80)⟩,⟨Z1447,Z3339,Z4968,Z1447⟩,⟨Z1737,Z3761,(R Z5334 u20 20),Z1737⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1829,Z3984,(R (R Z5397 u20 20) u106 106)⟩,⟨Z542,Z2244,(R (R Z4443 u90 90) u106 106),(R Z5708 u102 102)⟩,⟨Z1164,(R u124 (R u120 Z2659 120) 124),(R Z4817 u102 102),(R Z7740 u128 128)⟩,⟨(R u29 Z1505 29),Z3536,(R Z5037 u106 106),(R u29 Z1505 29)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1948 u6 6) u54 54),Z4028,(R (R Z5447 u86 86) u106 106)⟩,⟨(R (R Z588 u10 10) u16 16),(R u45 Z2303 45),(R Z4563 u106 106),(R (R (R Z6345 u16 16) u80 80) u128 128)⟩,⟨(R u120 Z1236 120),(R u120 (R u118 Z2869 118) 120),Z4854,(R u120 Z1236 120)⟩,⟨(R u93 Z1591 93),Z3618,(R Z5216 u86 86),(R u93 Z1591 93)⟩⟩,⟨⟨Z334,Z2045,Z4200,(R Z5515 u90 90)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2395 45),(R Z4736 u86 86),(R Z7106 u128 128)⟩,⟨Z1408,(R u124 (R u122 Z3093 122) 124),(R (R Z4943 u20 20) u102 102),Z1408⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3718,Z5272,(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z2161 u10 10) u58 58),(R Z4271 u20 20),(R Z5593 u90 90)⟩,⟨Z1021,(R Z2461 u16 16),Z4778,(R (R Z7447 u16 16) u80 80)⟩,⟨(R u124 Z1457 124),Z3395,Z4974,(R u124 Z1457 124)⟩,⟨(R u103 Z1797 103),Z3773,(R (R Z5346 u20 20) u90 90),(R u103 Z1797 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u103 Z1810 103),Z3861,(R (R Z5364 u20 20) u102 102)⟩,⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),Z2210,(R (R Z4288 u20 20) u106 106),(R Z5603 u90 90)⟩,⟨Z1041,(R u49 Z2502 49),(R (R Z4792 u20 20) u106 106),(R (R (R Z7460 u16 16) u80 80) u128 128)⟩,⟨(R u29 Z1471 29),Z3460,(R Z4985 u90 90),(R u29 Z1471 29)⟩⟩,⟨⟨(R u65 Z130 65),Z1846,Z3996,(R (R Z5422 u86 86) u102 102)⟩,⟨Z547,Z2255,Z4495,(R Z5720 u102 102)⟩,⟨Z1196,(R u124 (R u120 Z2672 120) 124),(R (R Z4829 u90 90) u102 102),Z1196⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3572,(R (R Z5199 u20 20) u102 102),(R u63 (R u29 Z1557 29) 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R u103 Z2021 103),Z4065,(R Z5458 u86 86)⟩,⟨(R Z616 u80 80),(R u109 Z2318 109),(R Z4599 u102 102),(R (R (R Z6792 u16 16) u80 80) u128 128)⟩,⟨(R u120 Z1247 120),(R u120 Z2885 120),Z4889,(R u120 Z1247 120)⟩,⟨(R Z1627 u16 16),Z3671,(R Z5236 u90 90),(R Z1627 u16 16)⟩⟩,⟨⟨Z343,(R u120 (R u103 Z2066 103) 120),(R Z4220 u102 102),(R Z5533 u102 102)⟩,⟨Z900,(R u109 Z2421 109),(R Z4744 u106 106),(R Z7342 u128 128)⟩,⟨Z1414,(R u63 (R Z3233 u61 61) 63),(R (R Z4953 u86 86) u90 90),Z1414⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3737,Z5298,(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1820,Z3881,(R (R Z5373 u20 20) u102 102)⟩,⟨Z522,Z2236,(R Z4295 u20 20),(R Z5638 u90 90)⟩,⟨(R Z1116 u6 6),Z2575,(R Z4802 u86 86),(R Z7577 u128 128)⟩,⟨(R (R u29 Z1483 29) u61 61),Z3465,(R Z5003 u102 102),(R (R u29 Z1483 29) u61 61)⟩⟩,⟨⟨Z172,(R u45 Z1879 45),Z4008,(R (R Z5431 u86 86) u90 90)⟩,⟨Z556,(R u124 Z2287 124),(R Z4527 u106 106),(R (R Z5754 u102 102) u106 106)⟩,⟨Z1201,(R u63 Z2802 63),(R Z4842 u106 106),Z1201⟩,⟨(R u29 Z1567 29),Z3589,(R Z5208 u86 86),(R u29 Z1567 29)⟩⟩,⟨⟨Z302,(R u103 Z2026 103),(R Z4087 u102 102),(R (R Z5476 u86 86) u102 102)⟩,⟨(R Z748 u16 16),(R u45 Z2330 45),(R Z4652 u106 106),Z6842⟩,⟨(R (R Z1304 u90 90) u121 121),(R u63 Z3018 63),Z4925,(R (R Z1304 u90 90) u121 121)⟩,⟨(R Z1631 u16 16),Z3677,(R Z5249 u102 102),(R Z1631 u16 16)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z2083,Z4232,(R Z5542 u102 102)⟩,⟨Z967,Z2449,(R Z4769 u86 86),(R (R Z7425 u16 16) u80 80)⟩,⟨Z1444,(R u63 Z3274 63),(R Z4960 u86 86),Z1444⟩,⟨Z1729,Z3758,(R (R Z5327 u20 20) u90 90),Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1825,Z3886,(R (R (R Z5383 u20 20) u102 102) u106 106)⟩,⟨Z538,Z2241,(R Z4388 u102 102),(R (R Z5673 u102 102) u106 106)⟩,⟨Z1155,(R u113 Z2615 113),(R Z4807 u86 86),(R Z7684 u128 128)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z3530,Z5016,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩⟩,⟨⟨Z187,(R Z1945 u54 54),(R Z4023 u106 106),(R (R Z5438 u86 86) u90 90)⟩,⟨Z563,(R u45 Z2298 45),Z4535,(R (R Z6309 u16 16) u80 80)⟩,⟨Z1215,(R u120 Z2820 120),(R Z4850 u102 102),Z1215⟩,⟨(R u93 Z1581 93),Z3614,(R Z5212 u86 86),(R u93 Z1581 93)⟩⟩,⟨⟨Z328,Z2030,Z4103,(R Z5510 u90 90)⟩,⟨(R (R Z773 u77 77) u80 80),(R u63 (R u45 Z2385 45) 63),Z4676,Z6856⟩,⟨Z1383,(R u124 Z3035 124),Z4931,Z1383⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z3712,Z5262,(R (R (R Z1655 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u70 Z383 70),(R Z2157 u58 58),(R (R Z4262 u20 20) u90 90),(R Z5587 u90 90)⟩,⟨Z982,(R Z2458 u16 16),Z4773,(R (R Z7444 u16 16) u80 80)⟩,⟨(R u124 Z1448 124),Z3352,(R Z4970 u102 102),(R u124 Z1448 124)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z3762,(R Z5335 u20 20),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1831,(R Z3986 u20 20),(R (R Z5398 u20 20) u106 106)⟩,⟨Z543,Z2246,(R Z4451 u90 90),(R Z5710 u106 106)⟩,⟨Z1167,(R u120 Z2660 120),(R Z4819 u106 106),Z7741⟩,⟨Z1553,Z3540,Z5042,Z1553⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1949 u6 6) u54 54),Z4030,(R Z5449 u86 86)⟩,⟨(R u74 Z594 74),(R u45 Z2305 45),(R Z4564 u106 106),Z6541⟩,⟨(R u120 Z1237 120),(R u120 (R u118 Z2870 118) 120),Z4862,(R u120 Z1237 120)⟩,⟨(R u93 Z1593 93),Z3619,(R Z5217 u86 86),(R u93 Z1593 93)⟩⟩,⟨⟨(R u103 Z335 103),Z2048,(R Z4203 u90 90),(R Z5516 u90 90)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u63 (R u45 Z2398 45) 63),Z4737,(R Z7117 u128 128)⟩,⟨Z1410,(R u124 (R u122 Z3094 122) 124),(R (R Z4945 u20 20) u106 106),Z1410⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3719,(R (R Z5278 u102 102) u106 106),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z2162 u10 10) u58 58),(R Z4272 u20 20),(R Z5598 u90 90)⟩,⟨Z1035,(R (R (R Z2484 u80 80) u110 110) u128 128),Z4779,(R (R (R Z7452 u16 16) u80 80) u128 128)⟩,⟨(R u124 Z1458 124),Z3430,(R Z4979 u90 90),(R u124 Z1458 124)⟩,⟨Z1799,Z3820,(R (R Z5347 u20 20) u90 90),Z1799⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12789 ok12789)
