import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s31036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 117659824472116) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 9371810776238875213870) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919785) (lf 1130538759554515012) (lf 17248919785) (lf 17248919785))) (node (node (lf 11208417415) (lf 1335392) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 7822176177757792567324) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1144052852273938508) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 140746615619592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10182981059645083369476) (lf 954858784151683107) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 1116987276191432734) (lf 105015642742935) (lf 105015642742935)) (node (lf 2089183) (lf 1130493675953225742) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 8560172045895129923620) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399822) (lf 105563585773596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 136350716723240) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 137999715860516) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 1153055658313941062) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3162487) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 116561118134336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663119) (lf 1135006070465986612) (lf 1663119) (lf 1663119)) (node (lf 68727329415221) (lf 140750776918086) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2885804043) (lf 107212853477404) (lf 2885804043) (lf 2885804043)) (node (lf 167130062749736) (lf 6715398554930970476572) (lf 167130062749736) (lf 167130062749736)) (node (lf 1549291054346960968) (lf 698140414741495816) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140754200477928) (lf 1153011673955860492) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 117110136283269) (lf 1144019866924638272) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 864777996316704798) (lf 516157) (lf 516157)) (node (lf 1876163) (lf 140754333843470) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 1153029267886997542) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 10603823134) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 7084333445201925619756) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 891803996086911014) (lf 15638241449) (lf 15638241449)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 2031692) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 1117009268034928694) (lf 16309215443) (lf 16309215443)) (node (lf 136905641074869) (lf 1130533264412213352) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85771370446980) (lf 89620801650718) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864357) (lf 1116998271173656604) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 1062934733338279944) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 1044913185855569934) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 6443073603) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 9372080983420424912926) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 1130533258775068692) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 127550328864824) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 11275075624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371765739143089799212) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 138001863180344) (lf 15906726061) (lf 15906726061)) (lf 3457357))) (node (node (node (lf 1543577607) (lf 12080930868) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 17047683198) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990909030104334484) (lf 9298113881832055013440) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390102) (lf 140754334679156) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 11745353871) (lf 92369916100648) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 9372080982320913285148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 76974068793356) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099197104318) (lf 7305793441184017317910) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253979) (lf 1144031961552699459) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 810740296735686696) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 1130533258909286422) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 8707908145663846449220) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 98967723868206) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 17181925432) (lf 16040911023) (lf 16040911023)) (lf 3408225)))) (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 139650057355316) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996939) (lf 1135002771931103278) (lf 5167996939) (lf 5167996939)) (node (lf 140753462198504) (lf 108862053744710) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1122313) (lf 2031779) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 9371702679952213475356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 1144050659022061652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957968363702) (lf 1153029265873731592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99516339626131) (lf 136351521988660) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 783713201413275678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348696) (lf 882790748645785614) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 1153030367264423972) (lf 3293443) (lf 3293443))) (node (node (lf 12819095695) (lf 117658213859356) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 963862685006004264) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 1130533259848810532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211577) (lf 140753326932056) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335435) (lf 3309943) (lf 1335435) (lf 1335435)) (node (lf 127554691580068) (lf 138551351017536) (lf 127554691580068) (lf 127554691580068)) (node (lf 1826959) (lf 864791189114060854) (lf 1826959) (lf 1826959)) (node (lf 13724904574675183108148) (lf 129752774836312) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476770955) (lf 783713199668355102) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 9297942725255005323292) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 747682759421771784) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 882782498684698636) (lf 1040507) (lf 1040507))) (node (node (lf 47830836371475) (lf 117653516124227) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007679) (lf 963857187447865374) (lf 1007679) (lf 1007679)) (node (lf 1892547) (lf 747682760227078164) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 1044926379995103270) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 16644292638) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575929) (lf 9297942734051098345516) (lf 4362575929) (lf 4362575929)) (node (lf 16040960235) (lf 1044926383417786406) (lf 16040960235) (lf 16040960235)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 14227865684) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158293) (lf 9372080996614564446262) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 1108013062084804712) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 94568470126724) (lf 1134996726899245086) (lf 94568470126724) (lf 94568470126724)) (node (lf 93091568025198314593337380) (lf 954848888547246108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056395) (lf 1098963530357309448) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 8560027921910960783380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532435) (lf 139648916504652) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 7084324435803647606824) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 140754333892628) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 140753326932024) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113757855906) (lf 95669054717996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 1116998272247398444) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980484269) (lf 16845045816) (lf 16980484269) (lf 16980484269)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 6420178592157042720796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653250196) (lf 1135012667535917120) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538391) (lf 1153003977105915912) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 3422740499) (lf 3422740499)) (node (lf 31339772698647) (lf 756691603649003550) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353181) (lf 137998105247756) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002305) (lf 8560181045397803286550) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269899) (lf 139646433230915) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 7084369471799921393704) (lf 16980123837) (lf 16980123837)) (node (lf 7986864231) (lf 1107970730551590934) (lf 7986864231) (lf 7986864231)) (node (lf 3326247) (lf 1153052359644790852) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 11677564974) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 1116991675311751214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443)) (lf 3539297)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 116560447045686) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 9372080992216517935150) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 1062958374113345606) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740205152082650513412) (lf 16912769148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664227982) (lf 7084324429206577840156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 137999715434523) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 1044909887320686600) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147990677) (lf 954863182198366262) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 9297942726354516951070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556802136) (lf 137998239465486) (lf 193520556802136) (lf 193520556802136)) (node (lf 3416479) (lf 91265371144230) (lf 3416479) (lf 3416479))) (node (node (lf 1581213) (lf 139648446742556) (lf 1581213) (lf 1581213)) (node (lf 12953575599) (lf 7896161319033439420456) (lf 12953575599) (lf 12953575599)) (node (lf 13282128667113555558440) (lf 1130538757407031332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506491) (lf 140753998102616) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 127554691563656) (lf 14362001480) (lf 127554691563656) (lf 127554691563656)) (node (lf 14966907023) (lf 1116998272918487094) (lf 14966907023) (lf 14966907023)) (node (lf 139104664576213) (lf 138004682096728) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 7084369465202851627036) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 882790748243132424) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 1044912086343942156) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238822162438) (lf 16644595784) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 9298113863140357341214) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 1130511268542185492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1153052357631524902) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044026257412) (lf 95668786282536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 810742497369554988) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 1071947981182058534) (lf 1941613) (lf 1941613)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 14362083414) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 1135012667535720512) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150688575524852891828) (lf 1130534364192292972) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9961448981879698046982) (lf 1144001175226966046) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 1134992876326453276) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321749) (lf 140747891343368) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 8560172037099036901396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118209782210711) (lf 116554675683395) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 9371720700947792756776) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 1130494776001740822) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 11543314476) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 954857684640268332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324271) (lf 138004547862584) (lf 69826438324271) (lf 69826438324271)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 1597512) (lf 4765048839) (lf 4765048839)) (node (lf 3154468879) (lf 7822131141761518780444) (lf 3154468879) (lf 3154468879)) (node (lf 65426915254295) (lf 9372081002112122585152) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672183) (lf 747672308692598792) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161207443) (lf 94568939356204) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 9371702681051725103134) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 1130533258238197772) (lf 8523620447) (lf 8523620447)) (node (lf 17249050873) (lf 8560036937906308562980) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164998020038606860) (lf 1144052854756982908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 1116992774420742184) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 1071965570348023878) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 16644423726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 7896026214343152943150) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452463) (lf 138001863344196) (lf 140203773452463) (lf 140203773452463)) (lf 3260771)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 138550679928886) (lf 7046897705) (lf 7046897705)) (node (lf 12249052438445024641036) (lf 963869282075738164) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16309182643) (lf 1130537660177088582) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (node (lf 4362461225) (lf 7895981168451274506268) (lf 4362461225) (lf 4362461225)) (node (lf 53332287332425) (lf 698136016694919176) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315284712) (lf 1153051256106614792) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295670933) (lf 107215269199936) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542185) (lf 1116991674238009374) (lf 35737953542185) (lf 35737953542185)) (node (lf 942147) (lf 1130533258372415502) (lf 942147) (lf 942147)) (node (lf 3383707) (lf 140748628885542) (lf 3383707) (lf 3383707))) (node (node (lf 352291) (lf 98966650126366) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 9371909852132142661672) (lf 12819292319) (lf 12819292319)) (node (lf 16712016103) (lf 91269867438118) (lf 16712016103) (lf 16712016103)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 17046683720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 136351656247350) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028053) (lf 17181139032) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887797121270128132100) (lf 86866519416862) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864371) (lf 9371765730346996776988) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810587) (lf 85221278679048) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 140747018272782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642899) (lf 139651063988296) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1134993975838244894) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 137998642118676) (lf 7047258181) (lf 7047258181)) (node (lf 3293463) (lf 140750642249784) (lf 3293463) (lf 3293463))) (node (node (lf 99517145063557) (lf 11274879016) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 68726792429613) (lf 140748628738075) (lf 68726792429613) (lf 68726792429613)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 11543085091) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 2031712) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 136352327368768) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 1130537662861443182) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745222795) (lf 92363808899107) (lf 11745222795) (lf 11745222795)) (node (lf 846776247694688404) (lf 1117010365801742364) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6241820749) (lf 698140415009931276) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 1153030366190682132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1237129) (lf 1144030862041055299) (lf 1237129) (lf 1237129)) (node (lf 4094074909) (lf 783718699239850024) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 1130512368188047382) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 1044942872669519940) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 11543511084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561454579844) (lf 1117009267363840044) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958123) (lf 135250333057080) (lf 1958123) (lf 1958123)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 9371657643955939688476) (lf 7449468943) (lf 7449468943)) (node (lf 103366625961301253300994070) (lf 139654620758088) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 1153012773199069192) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46731190509587) (lf 1135001672419213347) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 774706002158518302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523603999) (lf 140746884603916) (lf 8523603999) (lf 8523603999)) (node (lf 1157564759124410560) (lf 1062939679261130788) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7896071247040891846696) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 1130511269615927332) (lf 15638257863) (lf 15638257863)) (node (lf 3195187) (lf 9003056051943247773766) (lf 3195187) (lf 3195187))) (node (node (lf 2751782949) (lf 105565196386356) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 864786790799114286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958125) (lf 1130533261996294212) (lf 1958125) (lf 1958125)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 12080382004) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 954858784151896110) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941737) (lf 140750642962500) (lf 1941737) (lf 1941737))) (node (node (lf 13355901063) (lf 786499) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 7895963154052764991516) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804653068487) (lf 1117010369559838804) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312403) (lf 1135002774548742190) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 9371720695450234617886) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826975) (lf 747682759824424974) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 1153029267752779812) (lf 3227907) (lf 3227907))) (node (node (lf 10671546511) (lf 10469572636) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 1134999473396187176) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 1062977062656868440) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3211639) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 117660629778496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827015) (lf 1135043457619820596) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 140754334302278) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033287691) (lf 756694358199435294) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 783712101901647900) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 1130485978969063432) (lf 778333) (lf 778333)) (node (lf 140754200461544) (lf 882782497342423052) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 7822230220957683957892) (lf 13086851144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499739) (lf 9371810767442782191646) (lf 499739) (lf 499739)) (node (lf 1876131) (lf 1130485979774369812) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 891803991590617126) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 116558836432926) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 783720898263105580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712016041) (lf 1130512369261789222) (lf 16712016041) (lf 16712016041)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 16912449612) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 9298113876334496874550) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 1071984265065775208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 94567463469188) (lf 136350381883422) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 1130533257969762312) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 140747018534926) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 13087014988) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 6420241649148895789096) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 1071941933398343700) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 130849266401336) (lf 3473693) (lf 3473693))) (node (node (lf 125905692565637) (lf 16644374568) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 864785691287486508) (lf 1613893) (lf 1613893)) (node (lf 139104127639725) (lf 108862053597240) (lf 139104127639725) (lf 139104127639725)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 139654889193596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269653364884) (lf 9371900858127027437632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390070) (lf 140753998143606) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 783713206178758790) (lf 963877533915988008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 6420223629252828135454) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369885) (lf 882790748511567884) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 8560172038198548529174) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 16643784771) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 810740297004122152) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 1071941933532561430) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 8781695121958818873412) (lf 3227943) (lf 3227943))) (node (node (lf 100616656707719) (lf 100067235512366) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504451858498) (lf 1135043457082949676) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2089199) (lf 891820483057057819) (lf 2089199) (lf 2089199)) (lf 3473761)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 105565330604086) (lf 3825541157) (lf 3825541157)) (node (lf 12175328511995280900106) (lf 9298113871936450363438) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1990771) (lf 138001997561926) (lf 1990771) (lf 1990771))) (node (node (lf 1188972292462395396) (lf 2031683) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176664260774) (lf 6420241642551826022428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 9372081013107238862932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968232630) (lf 891787498916200456) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 117108525670547) (lf 1135006073083625524) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 783713201681711134) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457348696) (lf 1130511268139532302) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 1044925280483475492) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140077751713934) (lf 10469769244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 136350716756008) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1071946881670430756) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 1108016358136594520) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 139650862661696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1958031) (lf 7822284278442500816950) (lf 1958031) (lf 1958031)) (node (lf 139104933028083) (lf 138004547862616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624254603) (lf 783715955963707422) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 9371729701549977747484) (lf 12148170899) (lf 12148170899)) (node (lf 778267) (lf 1130494775062216712) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 1153029266142167052) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371463) (lf 117660831105096) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 136350045667358) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 1130494775867523092) (lf 1990891) (lf 1990891)) (node (lf 3326223) (lf 1071947978161979430) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414894044227608610) (lf 138549069316126) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (node (lf 3020251149) (lf 16644735060) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610181) (lf 954868679756546112) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513108) (lf 1130538761970434152) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 136349911416860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1663131) (lf 1130537656016338952) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 140747420925972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782145171) (lf 139646433067075) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 774711499716657192) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 738675561106538518) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 140753461166136) (lf 3408159) (lf 3408159))) (node (node (lf 8412490009117514285188) (lf 98967589650476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 9298023798844391161900) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104127590573) (lf 127553751547960) (lf 139104127590573) (lf 139104127590573)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 6715326497336932417564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 1144019866924875840) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 738665109437841416) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 7895963155152276619294) (lf 65424767508519) (lf 65424767508519)) (node (lf 138553297895580) (lf 1044920335097200652) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249067257) (lf 1153030366324899862) (lf 17249067257) (lf 17249067257))) (node (node (lf 1286173) (lf 138555109113923) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 819747495990444072) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 1130538756467507222) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 1153055658179723332) (lf 3162411) (lf 3162411))) (node (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 7084369475098456277038) (lf 15503909063) (lf 15503909063)) (node (lf 140203773485231) (lf 107758045659163) (lf 140203773485231) (lf 140203773485231)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 117659958689846) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625468997) (lf 819754093060210740) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 1130533262130511942) (lf 16443662515) (lf 16443662515))) (node (node (lf 1188989886728839174) (lf 16912449603) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8781505959233624260750) (lf 774704902646890524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 16845045787) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956300021) (lf 1071931485487562760) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295474325) (lf 136351656992822) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558581) (lf 9371729702649489375262) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 1044920335231418382) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 1044926379994841126) (lf 3449251) (lf 3449251))) (node (node (lf 12886196380) (lf 92369580261406) (lf 12886196380) (lf 12886196380)) (node (lf 12953575583) (lf 9298113868637915480104) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 140748495478820) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522875) (lf 1153055660864077932) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 786504) (lf 1400875) (lf 1400875)) (node (lf 16040648847) (lf 9298023804341949300790) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576181) (lf 134148673929304) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 24740957888523) (lf 86866250981406) (lf 24740957888523) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 7822239228152575868956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 140746884317196) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546408279781031942) (lf 138546787188803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 1117010365935960094) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 891797948303196180) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 891820483057057848) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 1116991675177533484) (lf 565315) (lf 565315)) (node (lf 68726792478797) (lf 1130534359494672422) (lf 68726792478797) (lf 68726792478797)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 16644751446) (lf 3020201997) (lf 3020201997)) (node (lf 102762974726248130400632900) (lf 1144019866924679232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 1130537662727225452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1215997189164187654) (lf 774711505823563816) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573461) (lf 1117009266290098204) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321741) (lf 140754333794312) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 1153029266679037972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7896026205551422750854) (lf 116561319559252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 6715398561528040243240) (lf 4362575901) (lf 4362575901)) (node (lf 15906676933) (lf 85222217941014) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8707755023276515573828) (lf 3178789) (lf 3178789))) (node (node (lf 30239724216359) (lf 11543347244) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 963864884029227052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438291503) (lf 130852286480440) (lf 69826438291503) (lf 69826438291503)) (lf 3277145))) (node (node (node (lf 9597689991) (lf 622627) (lf 9597689991) (lf 9597689991)) (node (lf 7449468971) (lf 7895918118056491204636) (lf 7449468971) (lf 7449468971)) (node (lf 65426781003799) (lf 963886874261880904) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440087) (lf 747672310840082440) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7748434236364146507923) (lf 107213927055404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 6420241643651337650206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338079) (lf 1071941932861472780) (lf 6510338079) (lf 6510338079)) (node (lf 141304224751809) (lf 8707610890496253411364) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10537312397) (lf 1144052852273938499) (lf 10537312397) (lf 10537312397)) (node (lf 16980091053) (lf 9297978760649094119464) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 90170355810340) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 140750776631366) (lf 3211569) (lf 3211569))) (node (node (lf 8486322021408760414342) (lf 138550143057966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 819750796135940142) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 1044942876092203076) (lf 17114718383) (lf 17114718383)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 139650191573046) (lf 7046766601) (lf 7046766601)) (node (lf 12249124496039062568972) (lf 136351522029620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92368171745412) (lf 783712100156727324) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362444841) (lf 1116987276057215004) (lf 4362444841) (lf 4362444841)) (node (lf 12691792317210438565960) (lf 1130481580922486792) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153058410315284712) (lf 1153052355618258952) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 99516339626117) (lf 105558217064483) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511056563710617616424) (lf 819741998700740638) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 106994141370981130044981282) (lf 1071941932995690510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 7305793449980110340134) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 100066161770526) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1144050656069271592) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 137999849816102) (lf 15638257833) (lf 15638257833)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 14227767372) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 954863182198439990) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028021) (lf 17180876888) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293049483) (lf 107212987531294) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 864776895194464284) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 137997836812296) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675216444) (lf 882783598196326414) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671546503) (lf 116553870311491) (lf 10671546503) (lf 10671546503)) (node (lf 1564843) (lf 1144001175227203614) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 1044920335634071572) (lf 7047258149) (lf 7047258149)) (node (lf 3326231) (lf 108857557303352) (lf 3326231) (lf 3326231))) (node (node (lf 125906229469349) (lf 11274911784) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 819749695013699628) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 140748629434406) (lf 68726792233005) (lf 68726792233005)) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 16912449632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134705007206597) (lf 1144019866924712000) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 1108016360619688046) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 96217938911367) (lf 92369916067880) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 9371909845535072895004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369941) (lf 738675560435449868) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 140747421188116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1220745) (lf 117660831187030) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 7822203205952626606120) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 137998776336406) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 1062957271447437380) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 16644407340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125357547602052) (lf 9298113870836938735660) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 138005219033144) (lf 16040943791) (lf 16040943791)) (lf 3539291))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 6346436651858344083484) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 136353669611596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 74772696727560) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465157) (lf 107214061240366) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 774706002426953758) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 140754333827084) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 140748494667812) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 95667980976156) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 954855485617012776) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 891802896575283236) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 1153049061244076102) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174565) (lf 12080185396) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 864786791067549742) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248936169) (lf 1071964473856475204) (lf 17248936169) (lf 17248936169)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 16644472884) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123517960) (lf 963865983540854830) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2105581) (lf 140750642700356) (lf 2105581) (lf 2105581))) (node (node (lf 13356032135) (lf 1597536) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 1116985077033926684) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804116066455) (lf 9298122900026426048596) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 882780299661443080) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 98966985834548) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 6715398556030482104350) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587295) (lf 85221681070094) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 891802892078989348) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 10469605404) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 1144006672785145896) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 1130531060825522212) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1071984262045827160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 12885688384) (lf 128104447385737) (lf 128104447385737)) (node (lf 1958087) (lf 9372080995515052818484) (lf 1958087) (lf 1958087)) (node (lf 13724936101522781798484) (lf 127553751547992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033517067) (lf 774708756708950046) (lf 5033517067) (lf 5033517067)) (node (lf 3691421747) (lf 7822203199355556839452) (lf 3691421747) (lf 3691421747)) (node (lf 761931) (lf 738675560167014408) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 76971719983116) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 116553870278723) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 954849988058873886) (lf 1007677) (lf 1007677)) (node (lf 1925351) (lf 738675560972320788) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 8560181054193896308774) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 7822203208151649861676) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 91269867700262) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 17046683724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929188018558074372242) (lf 1117010367546572854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 1130534363923857512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 94568470126730) (lf 136350045593630) (lf 94568470126730) (lf 94568470126730)) (node (lf 64324987297813) (lf 9371810766343270563868) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056403) (lf 1071941932593037320) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 1153052356020912142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429905047) (lf 16643620931) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 6641602578033813061672) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 1130537656821645332) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 17180590136) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436549) (lf 138549740404776) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 7822284272944942678060) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980484325) (lf 138001997414456) (lf 16980484325) (lf 16980484325)) (lf 3424597))) (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 6198817663272125448220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098995421161226388) (lf 1117010368217661504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 140754334695542) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 6715371534432717832222) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 891797947766325260) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002361) (lf 1153029266813255702) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302683) (lf 16644595808) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7822230227550390878248) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 1130534358420930582) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 1153049061109858372) (lf 3260711) (lf 3260711))) (node (node (lf 127005875314855) (lf 105564793733166) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664485213765386246) (lf 1144050656337707052) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114718383) (lf 891820488761327684) (lf 17114718383) (lf 17114718383)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 12214403126) (lf 2751766537) (lf 2751766537)) (node (lf 1925323) (lf 9371900848231422787630) (lf 1925323) (lf 1925323)) (node (lf 7986913395) (lf 1044943975603830854) (lf 7986913395) (lf 7986913395))) (node (node (lf 1188989884648439812) (lf 2031811) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 6641602571436743295004) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108003719927611542) (lf 1144050659156279382) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 8560181037701221892104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117110136283283) (lf 100066497462326) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 7822203200455068467230) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818524) (lf 891797947900542990) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326211) (lf 140748494929956) (lf 3326211) (lf 3326211))) (node (node (lf 1302685) (lf 16644276252) (lf 1302685) (lf 1302685)) (node (lf 8523341855) (lf 1134999473396219944) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760200) (lf 1130534359360454692) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359035) (lf 140753461166168) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 622664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040681671) (lf 7896071254737473241142) (lf 16040681671) (lf 16040681671)) (node (lf 136905641320661) (lf 130852286480472) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476787339) (lf 810737553727979550) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 6715425576528734748700) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 85221278416904) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 891789697939456012) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 13087014984) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1134993975838081054) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925315) (lf 85222083723284) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 140748629147686) (lf 3178773) (lf 3178773))) (node (node (lf 88255274378863047984037892) (lf 139648580960286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 810742495758942252) (lf 17248559295) (lf 17248559295)) (node (lf 16040943819) (lf 1062940781927301158) (lf 16040943819) (lf 16040943819)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (node (lf 7315234859) (lf 138552693194836) (lf 7315234859) (lf 7315234859)) (node (lf 48933972254741) (lf 963875879145504832) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 140754334580840) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 25840603750411) (lf 1135014319085289502) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025196665124454420) (lf 954848888547278876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956932425629850) (lf 1107970729612066824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 7305793440084505690132) (lf 2089087) (lf 2089087))) (node (node (lf 100615985488007) (lf 963886874261880899) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 774711499985092648) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241477) (lf 1130493676490096662) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 140753863868472) (lf 3440927) (lf 3440927))) (node (node (lf 8412526037914533249156) (lf 100067101294636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 9371810775139363586092) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1135037413930598572) (lf 138004279394360) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 589859) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 7084261378811794538524) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 1135043458425126976) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204444672231) (lf 8707601867903835865096) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14161191059) (lf 810742495423397932) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 1116985077168144414) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911)) (node (lf 141304358969537) (lf 140747555405846) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10478164980977407000588) (lf 139654621061246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 819747496258879528) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 140754333909014) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 1044943972181147718) (lf 3195179) (lf 3195179))) (node (node (lf 6715398561535624495238) (lf 117659421818926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 819750794525327406) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 107762542116932) (lf 16040943791) (lf 16040943791)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 12214599734) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 98961147363380) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 1071965573368102982) (lf 16577880275) (lf 16577880275))) (node (node (lf 1188989886728839172) (lf 17046986878) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 3154485289) (lf 774704902915325980) (lf 3154485289) (lf 3154485289)) (node (lf 48934106603593) (lf 698134917183275016) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775554793) (lf 140746615881736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925125) (lf 136351656206390) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 810734799177547806) (lf 31339772813353) (lf 31339772813353)) (node (lf 827459) (lf 1130531059349127182) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 1062940778772758566) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1117010366607048744) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059530792) (lf 140748495216676) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 2031688) (lf 3154485291) (lf 3154485291)) (node (lf 1071978770662473870) (lf 9371810780636921724982) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 134706483601589) (lf 138005084799064) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 24740957888517) (lf 107212987498526) (lf 24740957888517) (lf 24740957888517)) (node (lf 1482805) (lf 1116992773615435804) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635)) (node (lf 68727329366109) (lf 1153012773601722382) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671546515) (lf 138551552344136) (lf 10671546515) (lf 10671546515)) (node (lf 1548443) (lf 9298122870339612098590) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 1130512368053829652) (lf 7315726437) (lf 7315726437)) (node (lf 3211543) (lf 107758045659192) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 100066832859176) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 9297969755648862617644) (lf 581699) (lf 581699)) (node (lf 68726792478765) (lf 1130537658029604902) (lf 68726792478765) (lf 68726792478765)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 11275624488) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 138552827412566) (lf 7315234853) (lf 7315234853)) (node (lf 102762089264516544363790356) (lf 954868679756578880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040562678857908) (lf 140754334613612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96217938911371) (lf 878296496611885096) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 9298113862040845713436) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402717) (lf 698136016963354636) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 891794095985967124) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237141) (lf 136353669611587) (lf 1237141) (lf 1237141)) (node (lf 8389140541) (lf 7084333443002902364200) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 137998776074262) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 8781541999571487998020) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 116559775957036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 136350985158700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1648378493627318318) (lf 138004682096696) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3293529))) (node (node (node (lf 10134560903) (lf 1597516) (lf 10134560903) (lf 10134560903)) (node (lf 3154436111) (lf 1116979579475705884) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 136353803845704) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440055) (lf 8560036922513145774088) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1220629) (lf 136350984929315) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 6641602572536254922782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604055) (lf 1107970729880502284) (lf 8523604055) (lf 8523604055)) (node (lf 17249050817) (lf 1153012775078117412) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832345229) (lf 86871887822876) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 9371765736944066543656) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 137999715598372) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 8707908146763358076998) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 139649654702126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9297978763947629002798) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960233) (lf 1130531062973005892) (lf 16040960233) (lf 16040960233)) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 12885491776) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601103884) (lf 1135006070465953844) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007157) (lf 1130538759688732742) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 783715955829489692) (lf 1138699) (lf 1138699)) (node (lf 1369129474180087848) (lf 9297933718055750565916) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12691792317210438565960) (lf 698139315229851656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200477940) (lf 1153055654153191432) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108525670533) (lf 136352327295040) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291048) (lf 1116992773749653534) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1892581) (lf 1130534357884059662) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 882796792335859750) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915945) (lf 882796796832153638) (lf 136904835915945) (lf 136904835915945)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 14362001484) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 1135007169977614390) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205973) (lf 17181925464) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95118293049477) (lf 954849988058832926) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 864776895462899740) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 1044920334828765192) (lf 1827019) (lf 1827019)) (node (lf 14020088513050138345532) (lf 1153029266276384782) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282224791) (lf 117653516156995) (lf 12282224791) (lf 12282224791)) (node (lf 1564827) (lf 1135043456143425566) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 1130531059751780372) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 1044943972181000248) (lf 3375389) (lf 3375389))) (node (node (lf 125905424130181) (lf 116559507521576) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 7822239236948668891180) (lf 1630403) (lf 1630403)) (node (lf 13429720636300764741676) (lf 140754334040102) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3391821))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 17046683744) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 7896161332227578953792) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 1130538762373087342) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10671480967) (lf 92363809120296) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319574676) (lf 1135043456009207836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241820701) (lf 747682759690207244) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106302) (lf 1153055654958497812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10067542152) (lf 136353803845699) (lf 10067542152) (lf 10067542152)) (node (lf 4094009373) (lf 9371729708147047514152) (lf 4094009373) (lf 4094009373)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 1071964470836396100) (lf 3326245) (lf 3326245))) (node (node (lf 100617059377319) (lf 138550008840236) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 9371900847131911159852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 17181139000) (lf 17114718439) (lf 17114718439)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 6715371533333206204444) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038389123694614) (lf 1135023662652096588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805995245751) (lf 1044909887320424456) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46731190509573) (lf 95668450983982) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968418983) (lf 7822194193255813709854) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 1130485979371716622) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 98966515908636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 963862685005971496) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 1153051260267364422) (lf 3391797) (lf 3391797))) (node (node (lf 22542605918217) (lf 12080218164) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 7822284274044454305838) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958121) (lf 1130534361507938372) (lf 1958121) (lf 1958121)) (lf 3260777))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 57728185999399) (lf 138550545711156) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181279307) (lf 954858784151928878) (lf 7181279307) (lf 7181279307)) (node (lf 2105577) (lf 140754334285892) (lf 2105577) (lf 2105577))) (node (node (lf 7305658333200028598407) (lf 2031651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 9371909876321398472788) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363734) (lf 8560172030501967134728) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295408787) (lf 136351522775092) (lf 14295408787) (lf 14295408787)) (node (lf 855784546461073558) (lf 7084333437505344225310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348696) (lf 137998239203342) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3285391) (lf 8560181053094384680996) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 954855485617045544) (lf 8523341879) (lf 8523341879)) (node (lf 15503777959) (lf 1062939682415673380) (lf 15503777959) (lf 15503777959)) (node (lf 3178809) (lf 140753058463832) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 92919873962120) (lf 16644571200) (lf 92919873962120) (lf 92919873962120)) (node (lf 1630351) (lf 864791188845625398) (lf 1630351) (lf 1630351)) (node (lf 13724936101522781798452) (lf 138004279394392) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9597722763) (lf 878296495940796446) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 7895990175650529263644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778323) (lf 1130493675550572552) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 140746884055052) (lf 1024123) (lf 1024123))) (node (node (lf 30238650327059) (lf 116561319460936) (lf 30238650327059) (lf 30238650327059)) (node (lf 516123) (lf 954849988058906654) (lf 516123) (lf 516123)) (node (lf 1990887) (lf 1130493676355878932) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 1153030367398641702) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 10603986974) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592313) (lf 1116988376642601004) (lf 4362592313) (lf 4362592313)) (node (lf 7449960523) (lf 137999850078246) (lf 7449960523) (lf 7449960523)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 117661971955796) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1135007169977778230) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1130537662458789992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 774704907278172292) (lf 136352529367070) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 85767007830044) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728667) (lf 1130534357481406472) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 738671708655091732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985488019) (lf 138546787221571) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 6715389554328785485864) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 1130538756333289492) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 140753058463800) (lf 3522845) (lf 3522845))) (node (node (lf 6641602578041397330052) (lf 139649252048936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336097181701) (lf 7896071249239915102252) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676909) (lf 10402594872) (lf 15906676909) (lf 15906676909)) (lf 3473749))) (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 6346391615862070296604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002017000365523092) (lf 9371909865326282195008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672243) (lf 1152999579059339272) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3422724115) (lf 1144006675268616232) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 7084306415907579953182) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832803997) (lf 85221547114508) (lf 14832803997) (lf 14832803997)) (node (lf 17249067261) (lf 891795195497594902) (lf 17249067261) (lf 17249067261))) (node (node (lf 1269907) (lf 138551552344160) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 1116991674909098024) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 1130537656955863062) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 1153051260133146692) (lf 3309863) (lf 3309863))) (node (node (lf 127004935774343) (lf 11677532206) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736542807803314182) (lf 9372080991117006307372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958063) (lf 891820486613844036) (lf 1958063) (lf 1958063)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 12214435894) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 9298122879135705120814) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 1130531063107223622) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205152082650513412) (lf 16912449571) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 6715389547731715719196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 1144052852273938528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372063017957162926262) (lf 1153030365385375752) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10537312389) (lf 107214598111286) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220062870) (lf 7895990176750040891422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 193520556818520) (lf 85221681332238) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 1153049058962374692) (lf 3350935) (lf 3350935))) (node (node (lf 1581215) (lf 138548935098396) (lf 1581215) (lf 1581215)) (node (lf 12953575607) (lf 1144006672785178664) (lf 12953575607) (lf 12953575607)) (node (lf 1621353597059760168) (lf 1130537657895387172) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3391803) (lf 140753863868504) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 14227767368) (lf 127554691580040) (lf 127554691580040)) (node (lf 13624729743) (lf 864791190456238134) (lf 13624729743) (lf 13624729743)) (node (lf 136905641320629) (lf 130850138996824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7453250302387237781643) (lf 819744752982736926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 9371756723147742019612) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608356753915930) (lf 137997836550152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 1153030365653811212) (lf 2056435) (lf 2056435))) (node (node (lf 10256632915856606773254) (lf 16643588163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 1117009266424315934) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 137998641856532) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 1153049059096592422) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 810742496027377708) (lf 17248559293) (lf 17248559293)) (node (lf 9224444023324234301610) (lf 1130533259983028262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 10940039198) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 139652204838996) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327403610133) (lf 136352327336000) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618382004) (lf 1071986464089030764) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 25840603750407) (lf 1144003926154002462) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517816152213) (lf 136349911449628) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 1130538755527983112) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 882786896731209748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118208171532423) (lf 963886881576763476) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 7822194198753371848744) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 747682760361295894) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 891820484265033796) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 105564659515436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 94563100852268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 129752774836280) (lf 1957999) (lf 1957999)) (lf 3539287))) (node (node (node (lf 4764917767) (lf 1335368) (lf 4764917767) (lf 4764917767)) (node (lf 3154468903) (lf 711654507863588892) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1144050657679884352) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204444672215) (lf 1153011673687425032) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12013723795) (lf 94563100622883) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 9297915704756752678942) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338135) (lf 1062934733606715404) (lf 6510338135) (lf 6510338135)) (node (lf 17249067201) (lf 747687701855387684) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164998020038606868) (lf 139654620758083) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091061) (lf 7896026211044618059816) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 1062958370959065158) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707362447522) (lf 11677728814) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 7822239238048180518958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718439) (lf 107760394633284) (lf 17114718439) (lf 17114718439)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 3825541129) (lf 16644489270) (lf 3825541129) (lf 3825541129)) (node (lf 12249124504285601153092) (lf 954862082686779444) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577880243) (lf 1130534361642156102) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342520455) (lf 17046683715) (lf 11342520455) (lf 11342520455)) (node (lf 4362461229) (lf 7822194192156302082076) (lf 4362461229) (lf 4362461229)) (node (lf 53332287348809) (lf 1130480481410842632) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956300009) (lf 1153049057083326472) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295408773) (lf 1135007169977540662) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558569) (lf 810734799445983262) (lf 35737953558569) (lf 35737953558569)) (node (lf 843843) (lf 1062934733740933134) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 1107976775717552166) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 95668115193886) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9298122875837170237480) (lf 12819292335) (lf 12819292335)) (node (lf 1621353596925313064) (lf 140754334023716) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 7181017131) (lf 16912449608) (lf 7181017131) (lf 7181017131)) (node (lf 1728595) (lf 963870381587365942) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 138005219033176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217805837) (lf 89620801486878) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 9297978754052024352796) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 78071231610894) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 139646433034307) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 9371909846634584522782) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 85222083985428) (lf 7852597349) (lf 7852597349)) (node (lf 3277079) (lf 1044942872669356088) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 9371756731943835041836) (lf 614467) (lf 614467)) (node (lf 68726792429645) (lf 1130538757541249062) (lf 68726792429645) (lf 68726792429645)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 139652339056726) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726248130400632852) (lf 963875879145537600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1099009161364930670) (lf 2023543) (lf 2023543))) (node (node (lf 10671480971) (lf 819747502097350696) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 9371900838335818137628) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 698139315498287116) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 8560181044298291658772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10134659209) (lf 1135023662652096579) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 783718698971414568) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 1130511268676403222) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1153030369411907652) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952419553314) (lf 117659287601196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125358554259650) (lf 954857684640301100) (lf 125358554259650) (lf 125358554259650)) (node (lf 17114718443) (lf 138005084799032) (lf 17114718443) (lf 17114718443)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 14227767331) (lf 11208302727) (lf 11208302727)) (node (lf 7449468967) (lf 9297870667660967264284) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1135024762163740744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775308983) (lf 8707610875103090622472) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139004465171) (lf 136350985904172) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 140747891376140) (lf 6376054815) (lf 6376054815)) (node (lf 17249018049) (lf 1044925280483213348) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 92369446043676) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 864783492264230952) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16577798375) (lf 882795697320525860) (lf 16577798375) (lf 16577798375)) (node (lf 3309873) (lf 8781695123058330501190) (lf 3309873) (lf 3309873))) (node (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9371765740242601426990) (lf 57730333745223) (lf 57730333745223)) (node (lf 17248936173) (lf 1062957274601717828) (lf 17248936173) (lf 17248936173)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 12885524544) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663175) (lf 1144013269854912564) (lf 1663175) (lf 1663175)) (node (lf 68727329415253) (lf 140750777180230) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1006739467) (lf 878297595318222876) (lf 1006739467) (lf 1006739467)) (node (lf 167128854790184) (lf 9371720694350722990108) (lf 167128854790184) (lf 167128854790184)) (node (lf 1549287205854937160) (lf 1130484879457419272) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905708437736) (lf 6125057699778824273932) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136348821) (lf 1135012667535654947) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331240) (lf 9297978755151535980574) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1990885) (lf 1130537656418992142) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 8560172046994641551398) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 10603790366) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 6641611587432091074604) (lf 17114325167) (lf 17114325167)) (node (lf 16712016101) (lf 1130511269750145062) (lf 16712016101) (lf 16712016101)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 786508) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 1144014369366573110) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205941) (lf 1062977065811017832) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 774704907278172292) (lf 963857187447791646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 7896071240443822080028) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 1130531058946473992) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 1153030365788028942) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429708439) (lf 10939531340) (lf 14429708439) (lf 14429708439)) (node (lf 2056383) (lf 1144050655398182942) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 1062934734143586324) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 140750776483896) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 117659019165736) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1116992774689177644) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 107762541953080) (lf 16980484331) (lf 16980484331)) (lf 3440973))) (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 16913465468) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364932) (lf 1117009268706017344) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 140754334629998) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222791) (lf 107213658587176) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 1144050655263965212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369933) (lf 85221546852364) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 140747555143702) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237595) (lf 1135024762163740739) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 6715425583125804515368) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 1062934734277804054) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 140750642413636) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 139649520484396) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276495052932) (lf 1117010366875484204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958119) (lf 17180876856) (lf 1958119) (lf 1958119)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 756690504405811228) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164807) (lf 1144030862041055308) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 1062924286098341896) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801187861) (lf 107214061273134) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 7895981169550786134046) (lf 135801968418967) (lf 135801968418967)) (node (lf 14967038111) (lf 738675560569667598) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 882795692824231972) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 100066027552796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 92365419773992) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 90170356072484) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1153052359779008582) (lf 3424565) (lf 3424565))) (node (node (lf 3825541159) (lf 116560312827956) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 9298023799943902789678) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105583) (lf 1130537660042870852) (lf 2105583) (lf 2105583)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p31036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a633b830c88cb11942598468a1bb01c486e50e78cee1232872c34105111dc63b8875ea1c70ba40ed50e18986121a86fc3bb00a60f6a86ed0b9216e02560cb8094a1b716942de50d981ca04c285bd0b70f69435e2b783e6a1ab018404850d388fe1332868c4fb0999433e2b585d4a19b15ac1f350cb82e6013c06050c98cce14c2181c06521710bf617e83030699431e41887ed0a3507ce0cf81f2904320bc41050bb80ca42ec046505f832e018c04ac57120bd024e04980010129431639f874aa187090c1a650c18072123a85fc1970ae6076a828c19705d2414404950bd84ea076285dc7230f2a1edc82d50b9876a15bc23683e8900320043b450b78fba1d9a85ad0b10b2542ce2c983e7216340fc3fb50af84ee0762247c3b30a86112c1e943e5876a0f92246c48d0976123a856c05702b942ae21d848aa153183c2ab8530a14f11341e943dd87760f72852c0390121428e027817320c920063ca88010b1d428684180650ffe427e048909d8fba1c82187c58300f20fba186c30d06720c3a84dc04720e540e60ca9038a133192c156864ea12f1d8c394c8250e5142560cb820503b2424e8278090a123065c07282e903b604c43b28737902a1cda171c1b902420b7e171833105bd423e0b086a909e20e343698fa102fd3f4e0428fd2a11b04fc27f848aa117044c2738462a11314042f186da9fcb0e7c7f2508786aa0d3c1a88bb4a10b12dc258839b0dbd1956338870a8c9f195428f864e8edf206c3b750838aca164a840c55b039d41fe307864ca0fb183c2ab864c83eb0e641ce81f4a0f70e5c18350798f2a20020d6c195007a09640d6506b8c1e41aa83bc11f05b941d605380e2a0e7029c061468f8d5a1aac37c468b8d16149c3475071833e41be2c281f49fd30e447f4506d90921e4e19687a10f2521164228785905a1e12835c57d0db21a22834c26304d608f406050678d121a1c1828488a0cb029c060506382d2058c060443d887a186a40ec831103941860d0823d005d41160329044a0bf0bac0ed505d804614c282dc57307cf0ed41f35059876a01c41f450578eb2207e40a881ea0ab0aa41a65053833e1604298505183b6413e3cf871aa09b01cc81847558eaa20c438e47fb8ff61dd64128774a0971644824c1d9208f1e7c3fb4771905e1dc2822c3b507ce023c3d7c7af105e1c6a821cdd7057e35123e2c82d0f8920d629886af0c2a133235cc4e30d721c4641a87110fc2142a35cc4e30d710f461d983d0a0830ed41f1503f905e1eba81ec2eb16d540ee0ca81ac8d731a9c35c46118d5e18442665039857e14ec02081aea06f14e41fe8592a06b065c03682e903b240ce18e875f105e1e1a818c23b015a038a817c6470d8d40b609f84ff0315032628283a10dc103160628017019140ae35684fd0d061b7a814c6430c6214c2252c35f0b761af220ec7e50fce1e7220dc41b094a1072813c4d10932141a812c6ab09ca18e43655023872a1b8223dc47b0e261d32810c15f0a16113c0b746c98d561b1c364860f0aa214c2380c05707b11bfe00987010dfd02ae05580c2a03f1ab433386df0976186a80ec50d0daa406e41f87dea0330e7c37150178a9a0f5a80ac5610b291cce29d81ac8e170e6c36e445b8e161cca22cc45908b61332140c0ad0502038a7ffc00d00023ffa809c2b106994046320869ea01f0ef42bc83eea01b0aa418447d38eba1e22383c7070fa6127a371c6ad0dc51e2e40a878a87bf0eec1ef500b8776067402c802ea013154c1eb5007a006164a3e8c00b00021f42397c8310e5d2036417880ca00b0d8c0c94481883e108c24084cc9a37347468d84cca0071d743fc50018ab601641ed47ab8fba1eaa3e8c1010fa2127a3aec8310ea91c3e387875c815f05a40574fff8a72164c7e783d29ffb1ff47fbc8150fa53fb62138ff68e933fb43a44ffb8b9e0a3a38cc7490e323fe63ef850c9fef10941474ff58d5a07d42c085850dc53fce2c281f29fe3067c0fa4fef81c20a3a7f6c8410fbd042e08e810b005d045e0838117005d3fae0708fe984760a3a7f3c7cd0a193f9635685010be61b827f1c19f0b0e07d2398c7070e611e9e3d38725904a1c92398c73102013f8640a8730900f20944034fdf8c1e192a3e8c7d10e5d3f7635586c88f4b20c43d24fd38b0e07ca3e5c8410f952c8e39f87e08f9b3e9c3f047138e261f3253ccfd31646064453c4fd3831e3f4a7edc7ab0fba1d6a7ecc3651f853f5e24f87a50fa320c43e84fd58efe20b43a04fd3831a2b1236ec6ad0db93f462c98fcf8f4a20c43fc48398efe20b441c4fcd84760a2a7e5c71510753f2605885b11f850c461888fc786820a4a7e2c1a103460d327e1c23b04cd3f06199828a9f5f1a9c7d74fbf9f620eaa3b5c7990e7f20dc39f46fd8dfa1dac11c4fbd83660dac130477d906e1df27ddc3bf07821332437c87110de00ba7dcc43908f53ede1548fb584760dac1a64fb382be138c0b74fb19f4e1e627d7c4e30d750f762ab83dc9f5b1d4c3cfc82f0ebd1c5e38b879e8fd71bf43f5851a9f5710ec2314fa9837208b27d3c83710693e963cb8fa390821d227d0c8470e9f1f9c3a7483f908220fa7cfc0b104cd3e761b582629f3720fc42087968e2b1c543a24f9993b602dc5204f9782be135c1a9816e8a230584279837f02fd143e28884a30a1d3e562d783470999) (ReplayFast.packedGroup 6 0x45fe1b58fc2a2fb04647d5517b827203ca8b7c225009601dc8b751798a9e072a823c2032252411c81b50d1887643428bbc0450a8e45d415f87ad0e1e06ba8bac44d07a545ce157830aa2e3151c81d8fdb07a545be2bd854f22db07cc0f881cd1f6e072a8b5c04d013545a62ad81caa14f03948538130a2cf441c23787078e0e1eca88dc0e5013e00ec1da911b220d459602183b301ca3e54877516380f2026a8b0c30d05d22dba8afc567041207628aec78305ed456e2b9807104ee1eda1e7c043079d45665298a5922af124c5254287850e16047f84ff5850e3fd2097c0e5025d44e689c9040a20f01bc88351558fbe142a8a9c38f07614546285914f8ef21f828a6c2a905b1452e2c281f0a2930ac421e5147848614c20fac1f52281451613c85d4a287159429c90b2a283140c0c5513f826e00ba89ec1ff0fb51e9e29f809f007e095c05c87a707a10f3e22683cea2770e6c1a651399fee1eca871c06d21c544de81f905aa26b1e94899c7f90b2944c629c81daa25f14dc2c9512d8a860f4a895c5030732062a894c27503b11c0e38180d2a24f0134892c54d07b5408613a9020a1630f9c8588594a24311bc848511d844601dc04d4ef78aee1a548754ef19de23bdc1018eee8e071ca4381459787b60f642ab84628b2b165c2898594a22711741ee50e980f2403a85ec505031542a66bd8d7d0999429e39b801286230e5c18850a180d209d42b381d8a12f14e42c850958afe0fba833d0b7217d092e12582b70ed94146351860f0d4101ae03590328f6f1edc82d504b8a6e165a824c55307b540ce82d857304ea1eda817c2e50d214086069909703b11ede3db876903b13bc610c81ff1de13fd62c081f09f2b3f8400948418b4a43c241bc58707dd20c626b9020905f3eec889482d8b0a419a413c063212920961fd90a09037081482848158ace412a3fac53522411fce2b390488fe3018c81947ef833e3fd23f3c6b11f291f9603190bc8fbb0eec85447db80e243a2399c1950e65129635384a48fb31aac817416f82be05ba0c0c16103011afe35386be835706540d541b1832a06c20d4c195035106be0ca81ae82e3057c0b8416d82be05b21e6c3b307990f3e1d983ce87ab0ecc1ea417f82c205fa0bec16102f907560cb81d487d30ed41f441d9832e07620ebc19703ad1b4635486d08daf1aa436b46d38d521b4a367c6a90d9d1aee35386ba8d7b1a9c35e46d58d521b523d0c3fd214d1d463d087508e8f1e843a347958fce1f92386c7950e191cae3ca872a8e471e5439147098fba1c223eac7dd0fa91ed63ee87b48e731f7439c47c190361f023dcc81b0f711dfe416877e8ef320dc3bc476d906e1db23dec8370f791dee420877a8f0321043c04705902a1c123ebc815104d102e412840a854f20c41534239906208e237dc82f0df5146e3fa851a8f771fcc28d47918fe2146a3c7c7ef0a3512be3ed84ae8ef71f5c25747798fb212ba205c7bb08150cb63c8832c8edb1e3c19642a78ef20a9a382c77b054d08e63b6823880271c1400947038e06004a37dc6fb00251c2638480128e1b1c3400950cd80d6433285fc071217d0c3e1de830e86070fe418141f5833e07d2840c19d210110f6357843c835b15040d650898d5a422282dc07120b540b60b2902ca073084c81c470187761c02811c6ad204540261dd9008a02f0eec80b428180fa0a02079c16701e5186e357861a848b068412246db8d5a1b6a36fc6ad0dbd1b8635686e083e3067c0f841ef833e07ba0bcc16302f1073e0ce81ce839b06740e641c9833a07220e5c19d039507b60cf81ec87b30eec1ec45af8d6216ba363c6ab0d8d1b1635586c48d871aac36143ef877a0fba159c1a3056511161e08444838f06740e3418b82ca062a365c6ab0d953ebe1b08fae87b70eec1ed43d787760f5a7f9c0811fe543ee28090fea16b160c87d502b873640aa064c6ad01913f8e0428fe2a0030eec8004b9586820cec18443e38aca0ed485a83e296f32e5435086f716f13f3e09a802e84d70ff47e741db8ace065c88e81da84cb0994199826aa14f010c853504b8406412a891c55321bd3ede1cb8fb68e8b1d1419687e70f211da63ca8768a24308642c850e3840e438a824c203032e405413b9048a097065c13b904aa23f13f480c4fcf808640dc7e790a6a23b411c2c94ff3833e0c147f9511b8dfe1ec288cc4c30921445e22991158fc21f0e41b87c2a14f0ecc29c90a6a20f0ed488351138c221334078844487a70ecc1e95111832e076a871c1970ace438a887c36f069941be040819f060a41ba886c56507cd000e001808ea21700d4048510981b200ba883c46f07d142be0cb90aea20b14e42b08590a207158c2c850798e4641e42c85101a0f21c8a87fc5f32031434e24190d28e43022c12b8721053e1f743bb50fd8ed2146c3ca87f48ebf1d7c417871b011510c621884cca1f70ef4041848507dd1fb62ea851b101e20c43f6509180da424287cd08b03254076278901c801f15a400750f78b4a1752402c831100940ce10282eb20660252393c82f0e4d20464128810a1eb095c29f841521b543ce3b8829ea1e317543c6c7690f2a206239dc8410f1a0cb2007c5a50cca208c41588310f2a1fb439d851b001e04c2877c0e521db11340218100a17b065c10090bca1d7183c34350e985d242fa7e9c19f1fa5)) (q (ReplayFast.packedGroup 6 0x59c0ce92a0a53f23c419a834704ce059c19e8169232e4a7c145819f25432174017529fa32e23a494d84cb02ce13040b48e03033e00bc94ec3bd08694a6e0b4816501c54a1e13c80e319a9465e8cb928719dd465e12982571b0d380e701827904ea36c2701c4cb098212e42638d0304ee346a478c335068e099c0b3833d02d2380c8cb842b05124a6c94e819d20164a6401783bd11e2337466a8ce319ca01a481983f307ea33ac1128c9491e3095c47888e8a53b0cf419a834704ce380c2158289232e059c0b4929f04ae4a74474802f077623c647884151b3a09d4684529f99ba335466d827504aa23a294ec335068e099c8cb825710b54a6e70181f7253217f494a529982ce05a40e5819d0a4200ba479c37f075523c60b3816911e223cc0175297a52e07e41068ca8a52f35bc1008ca4a52b4a5410782031add4a566c181f91b51465e19a834704ce380c0b38169232e00bc94a8df70a460f6a94acdad033a361c0fc8cef23a21d4c3cf9295084a384294ac57300e24a528cbc335068e099c7018dad19de0eec1de8df71c2200fc2b98071232e361c129854703f240ec3a9879f252b44a42158d16a32f36b41de8e110ae60eec6fb803f0a42072c0fb91971c7e089466083f52089465e0fb8dad077a38440388573077637dc1f9919700e215cc0b481650ece42840ec8d1704da038a948c58b045d380e0b38169033e00bc1dd83bd0a42380c6778df71c2200fc9488d87039607dc10f8221198238fc949c4010aca4112948c25310b94a3e2fe8e3e9c070eec1de91c904aa15044798e0319c6339402285fd19d615941f9928d841e401c3994e03882a380a945c5fd1be5380e1dd85ff1c05472629083bd0776472412b885ca393338c6728cdb0a7e072c0fb821f044232548e48ceaa51333cc6778535066a0d1c1338167067a05a466e828b04ee23a412a8cdb033a402c0178ce3077a3394475c07107e62052474c16702d223ac474802ea50f095466d528582d2059c8058ce30062012c64a84010b221ffc84e80912396019466a90b9884e33923ecc4e506de1f62383c46d0e0e42e2941c0b702e14a060ee822ea4ff04640ae527d893228d293dc5a302ba0154118527993d649de24c89e6a4eb0f041de8488a4e7154c2a8845ea4e313547df86bca4471bc4911526f89fe19dc0a8848aa4db1bc41ba84e924a23f7431592628f371e143cd526b8d6216b62d684cca4d305240a7802ea4cf13c4354815f09ae1de2932c241051d498e2e285bf0a61498631986450a61319e27784f118cd149e293851d0ca12c8e591850aa4bf2c8c286525d898612f4245525b830249663a4850aa4af20fc7d1838d246606042e780cb0869446627d91190869495632b8125211d494e0ee828ca4a30dd4363524f89d2488a926c11105bd492e2ac81cea493078c11342918cde13f436f428d85220cec146524789f604e424552458dd619bc84452438cde43ea252c4d30e221292920c1dd061918463088444a477179491d523f8226118291ec1dd172b2e54145523b873e1b820f7c58503dd48e622180f2a46f0da47ee5235a16a20dc1845233871a13e436a5231881e02ba917c555039547b607a91ec858f09241634ffb81963fea0e4c555039148b633886dea4570724914c5590aaa1b2a913c3e1086948962dd84df0d7d488e1ba8fdca443137c25242c98656092416448398c4620e290fc6eb0bca195290ec63b0d8d486e0f4907aa433171c2e08530a42f0e04369521586b6188c35d521383660aac16c520f8be6483a908c23b241f0e7c1474ff59fea0c32906c1b305b1482e0d98226a4130aa416e52078cae04941864845908a1b4a902c11908c520e61ad88390d75480e3c2874ca403155c1ed51ff907e1b528fec43f01e51f263a387c8a3f7099c1308555039947e61b084e30b621af28fbc11105b947d63608262a3e706cc16d51f1887612228f7c1d30da6211417a51ed8c3a0b728f5c07d005d47a604b8230a3cf17247ee51e5871a1b4c8f1cfa1030120e641c82caa3c30d0413151df8676098a8eec391051d476e32f86d285770aec12d51d98ab20722824c0572091475e09291d58cae0c2a8e9c1dd05111ebe03183f90ae602443d783e8a3a3151c8c74fd7889a010c7eb83d2a39f082c8c751cda34a0b043e951cb80be022a7edc045234a3f6c247510f8ca2192c154910e850f01f4143512d88a244b28e4c03910493fd603e8ff4a38f1c8c0495079a0f246ca01ac03507fe45d28e2c051039506a615f81a8a38708342a282c501161d540d746138c260aca8e0d09d011546fe02a855905ae07328dec05307b146ee29d918ea35f156c8d751b9a13a46de3ff8594a36b14ec2b09007231d46ce019805f011d46c603190aea35f01641ef51ada0f2023a8d5c7ff213a024a859c561216546a62a690dea227015c889443180724112217c42f086142be2b690aea34b0b048d251a78a8e0f428cdc56d0066466a8d2c545035d468e1fa83e6a343046416e519f85520c2a3e9c7d3063946762269170a26f44dc38d519b84fe4666047904f03b1465e3da83e6a32b161c0f8519387ce1ebc046519180d2462a8c7c03d04a640ea8c6c043057e06ba888c06d05d244428c5c09f204146261f9806f2285461e2ac81cca30b01141f981af2006420a8c1c2a9072e0c2a8c0c4b10915) (ReplayFast.packedGroup 6 0x1c3c05cc09f01711fae1f88bce8fcf401c0d647a781fe0b645d747218bf63342387c42b19310f462a091cf19590f0e0188c95009a012c671919719b60f0c29f820f0e661d743fc842519ca0fcc84142a183620a841e8842519c90f4615081b111e200c42de83c38bfa33aa150c1b111e200c41e183d1054216f42158d128b7b019429a821b07f615948d642a180ca00c42de82a11be601646c1820d035a47043ad42a187ea0a822dec53504360fec2b2907887a300c42128e0d04360f4438e842b239634321e8c5350996059c26084b9098e05a43d2875d035a42a48058de5082a10041e843c38bfa06c2150c4150f4d06c639081b1042e337c6e984b9099623c426084c70fce0d1c19e82a105161c840d8820d0436085c1e1828f0062006c00e833504ce16f4387841511d91c3e12b89d28b7b16f46f9853f21ea10541fa860b90121eac1e845bd8ad60ed412b85a50af635cc6df854f0a7e43d420a8531100623bc30587ea878701646b941b18e4223c40d885bd07861ddc1058cac8b7b06c464a88f105421c845a685a504da32c487a8803101a433c5d141b191e201343908b4d03621ddc1058dbe83630d1c19e82a111e2012c8cb84b9099601242d2872104da00c419a82670982131c0d88cdb21ea200c40685d50ad63fb485441b1841606c420a8cde836314fc2d28163152a16f4404880b0f561c3c1ea81b101fe34b25a6ccd50416374a390c2a111e200c43908b4d0eee09542a0903b0ea6203467a8cc5009a37ea67ac26d068e0cf42d285d50ad62e8c0268fed1bc92e8e1a3833d1fda32d25a6c335068e099c136833d051e2e8c66a85a5169a325487a88031fda20348678cb4969b012c8cb8b4d19b53356662804b1b152e8e29f803104aa40ec3a98757101a201c5d18cf3198a2d3620a809916992e8e2d285d521ea15ac85c47738eba1dca3bbc77700b2013465247779962012c6bb4721868e0cf4150828f04da23c40188721232e1ddc2a0903b15f71d5c3ba829e8e430d1c19e82a1051e1c8447848178f6a205a390c05502d2059c805826d00622bec5d1872119c60fd485c4ba382d2059c8058ba3011d2bee0b4816720162bea5d1c71d0e3e1e943ba829f04ae338c66b853f006a339a57dc0652172350c12b829f0ee6201487a88ed884e37923bbc0310996130425c84c7232e0a7c3bb909d0116019421390a8854323c419a834704ce34a48cb8afb17460a8465288ed19aa4a646b74cd59a522e8c15088ed194a0cd41a3826711e22bec8cb803102d2059466a8ff119ea1c7c3ba90f119fd346e279925a99eb00c426584c10972131c045806500c242a46a58145106d33562af85870af635ec6c180650a6a0fec8d648ed994a07dc94b821b03e215ec6c142a1974634a415081f7252e083410781f10af632f2150c8ed1a52465c0d687570eea0a841d28b9f82c605940c948ed97460cd41a3826711e234a457d91970972130426584c70fce00c466d8c950a82083481d87530f3e346c47691b119b923b62d28cdb0a8200c4106903b0eba1fe43ad909d0ea6065400d801d216633ac2bd8ff111da338c1d98b9f0fd6182c2d08530973f15ac672842723963352476ccdf19b6065400d801d066a0d0c02b854d19ae0b6429882bf0c1623b45cf87eb0ad2174c67a867b176d42ce2b085910806339a68dc335068e099c0b48165250e2d0a5d1c335068e099c4788d2915f6465c5d18cdb1a3607dc10781f919d642cc66e4d1ba536335413c809916852e8e478804d066a0d1c1338d2915f6465c0b481651a362e8c0d68757100e1dd487a90f101c63422878c279053d2e8e026816902ca35dc20a8ba304f233fe0718cfe9a37013468d92891aed346e0fb804d041e07e44e984151be642cc6ce4afba32e33cc6c58afb1a3633140268dfb082a2d3410781f921e1346e57d820d135d2bee2a08cf3006207dc0d687570eb61c9484e87ab15f6013466281f70996130425c84c72396022c68d80651a87109c70a4afb99e600c40b28dfb082a2e8c57d83d11a8602646624d438996130425c84c707ea02e470a80cd084e346a694c8f1066a0d1c133816702c612e426381692016012c02a8d291bf633cc6628d43082a095c54a91c903722ebc07f846117ad47265a68201043643c66d88e43216715ec0f84d2982d2059c80588f100960cd41a382670b4a34a48e48ce3192a14fc8788cdd03e2161c2bd8ce519d60fd4032821b216543c610090f0a393095c8e49289882a274a8e4c257196247246ce81f10b0e15ec6f28df307f6086c5a551c984ee08045a14d2980aa012c0b48167201600c40fb81b92392095c6948cb12512367494cc2770ada018c14f877103b14a260fb816902ce402c1108dbf1be6158494291ab0fe94a162018dec9a53095c0b184150a7e43d45d18a95175e202413b87ab07a20f5407f8d29193a08842008d3aa39307dc2d2804b02d2059c8058ce3192a14fc8788cdd044233ac2b09284a1e309dc2b680631c7f43c40ec48f1866a0d1c1338167067a05a4478929f033a06948059299005e0ef49508e3f04ae47246798ce319ca3374944828b04ee33ac1128c9507ea23ea71fc3bd068e058c19e8cef1c9e37dc7088e3f051636b413b88ff016e227a71fc56b007e07dc10f8221198238fc1fa8065011e440484b52a1866a0d1c133929f02d2))) (q (q (ReplayFast.packedGroup 6 0x95c4e448fb8c0607dc091875f196a02146548c95013e017465e8567204123a612b829e913f091c474475f9972048c3af8ca90102328423784c1098e0f842448c95068e0cd444f8279198a17e447d489f82461d7c65480811942130426383e10912032c1a3833d113e0a3c2fc846f192a0d1c19a88fb84ce330412b89d691d3094c9178ca4913f048c0408ca108de130426383e1091227b23afc75f024615cc64a809f00ba40823d7c46f0f5d21be2158cc48ee715cc84841238172048c43788d501321dca44ec89f113a0fcc1fe8e08913f37946f983f71bd922766bd8e0c90df02e430188fd02d2059c44e802f0172048c46a877310de17e4302889f043e21741298d92913f0d1c0b1833d05164a6c701889f11d202dc47f486f91fa05a40b3889d005e0ef405c812311aa1dcc0fb84cb068e0cd4260833d048e098410f88fb10de37946ce856500e2352c46a8d9d0856462c68448fb877a36a4706857300e223ec215918b1a2523ee1de84cb068e130419e8d4a90df0ef41a3833d10de0a2c94d8e0311f60fcc6d08d0d1c2a42843b890f090df0ef4215886f07e636846868567232129ee034902090df059c0b4886e91fb05a40b3889d005e0ef405c812311aa1dcc0fb8ce511aa338c2fc8cf30c0615ac67583f30a7216443fb903f19ce441c0ac8cd8913b02e41a3833502c60cf40ce819f04c217e4302828b2536380c474889d11fa02dc67b48d58aa61dde02683da8ee72e8c19a83470246235402582610ee61ddc0248a7b19ae094c4d74a7b898e12e40248461009629ec687825319ce0ff46e94a7b866a058c1a18b4f14f603fc16c8b448eef012402580890972131c3bb8d251afe118422689bc9747048c46a804b0ee608641078d7291ab026c09147738246235469b877291ab2e8c6758347066a067400d819f04c2360c94a825311a91dce3b98d769b17012c1304d7b87e238926bbcba31be6048c25c84c71aee35ec6c584271c1a056c71284611a760fc46e9c44d16f535ee1a3833d051e35ea6c5c1230136048c5d1804b1b06082c6e54d7b8996130494d9195086935de7218347067a36a41458277136207fc6e54d4b85164a6c21a4d0f9a1e338a6a1c1450cee0c2a69bc16702d20eec026802e9a671b943634d298bce0a2a687c2531aed34161a3833d02d205940718433051523560b3816911a623540174cff89820cf430085f50dc2395c77b8e5a99eb18ac30d4cd589f24792668d0b502b933263008cd08ebf07fc6564729811e413c857471f80c61d7c857412382462e8c65e8cc9068e1dcc19e8427051e33546758d13013e390c13c805f0066034c394871f239533560fb8201232a36a2664c123174632f467580330ee6390c0b381691c1a15ac6648e431c1a15ac65e80331be60fd466a4cdb842e372a66ac065232533268058d83041a38941fc90449747180c05c4ac98996130421a47738bf202e2091c0b90bf2048c5648ba308060fec6738bcf1c5a109c10d8d7f1a1e094c8dd877321e12f3e10d84cb098212e426390a91c2a14ec8dd8561175f1d743fc858e974702e43028cd09593048c1a38167067a05a48058ac9192a331465883f3196a109c64c828f04f22e8c0fb8203232a32a25d1c16902ce06741de802f02c626c44bd89e9036a2d3605b89c8959305a40b3900b11e3100494248038a561732091c8f1024602e42fc8ac90436059c0b48ce71c5a38240198561236a01946bf808f201642744018dec959302e42fc88f10436048c0b3816919ce38b42b091b51afe402c6f690970ffe42748d984271a1d23c60918cb891df083c8dd41238172059c0b4812311de3254658900b194a083c8da8cc50bee3342477c21b11db46e4049480b8eba44ca401c7ff212d1fae03283e882471fac10d91b90fd6048c10d803919be46cc0478d0500ca109c6e147eb995a048e29c816702c608643f5859304d61fe43ff87a50eba42740498c95193a00fc8e883d3091e32942238cc900aa0b5c09147eb843244cc2b385650432059c0b487a50eba1e842ca87ff213a024c64a8cb5195232748e8819f194a01541de802e8fcf16a482947a780ca08440484725840a02421e1c5250b990a861758b5e836311b43d740b991e20cd41a3826703620a846fb83c31982012c8cb80b91c2227441e7c3f11c5102e621281b111e20f0c660804b1b0e0cd41a38267054237dc67787a723a21d5c3928031232e012469f8e4f079e0cf425c84c7084e3fb468b8279017211841e28ba48f4f082c6e743cfa2e2113471443c383620cd41a3826711e20a846fb803119de0f0c6c380551bee0f441e7870f87fe38a21e8c2171b9d0f3e1e8871d0f4a34fc6fb81630972131c7148461079e11345e880b715910f0e10691d10eb6427404991cb07ea0f0a150c03100b2013402b91971b0e330469f820d05420f46714809323960fe41e1cd17084e3842150c20d0e3a1d740d48dce836323c419a834704ce06c415083d1098e12e4026804908c2012c1e182570e1e10545eb87a71a6e1fac2128d328f4f058c54a833506861e9a387c04d0eee37b42128de525161504107856507ee1f9a1e8c8f103620a841e18cb9084a32d438784150eee15041e8875d0ff217f465e820f0aca0fdc2c8470f854206c44788335068e099c1e18425196a32e412b80310fd61ddc1e887570e4a) (ReplayFast.packedGroup 6 0x13c658826b1939132e26584c1244d205601a80d10f6e326465c80b9010e32a40348815196a21b465e83f7206521b601a80d1010e32e43db8c99195201a440a8cb5053e02e48d48cb107e240ca40acca9053e448c2128cb1198a20543018cbc902b14e41fe88148f6f00d40688cb9053e02e40b19063084e32840628031009e014465a8cb1048e327465283f12339034605c80d102461edc03c808710da025c4dc486d91aa22723dbc0d10246021c2fa80790f6d0346068906290370564245408f80e2023a3f2c0450a8e40ea3dbc4cb098201cc21a47af80fe3412387c02520b90f3e02e909f0eb5023e2b987b6806b00d4301808680bb151c8c64035810e017401a912311e200d402e8087224637cc1ff8e24806b02e438780351b52023c70687af0ae60f3a3d7d06300b9023e02e87af077a1c3c02e816702d2023c6c180c7833a0144017408f80ba00d43878da90172018c3f28df30072023c38e87a50a8e418c027881b1a7500d6387805d0fca37cc05c80c7077a2d3c02780511a76360c2a380931c4a1c743d28034818f021c0b181691c1a21b46c1825f00a2031a436c7e51be6418c0278d3b0a8e019401c80b9011e1c743d2881ba2ea38923f2d123010d1ebe00a90628e53471c3d6470f817246ac05c85948bf314e4218c5670b210f3e018904480bb02e4043812300ba0f3c218807d00f61ebc2fc870f0e5233746d08d4f00661594047871b207e441c6d247298172048c218807d0f5e021c1e785f90e1e01ec02e85670e5200cc40d8cd88e53048c02e80b9011e1c6c3cf915f04ee048c05c807d00f623ea387c12300ba33ac6d48e4300661ca22fcc5f90fca1c3c70647e587f61f923d7c0870bee048c218807b00fa0f3c02e8e1f0f5e00cc6758cd919ba0fec2b2881b9036337a3d7c123079e10c403e80870bee387c3d7870f217636a23f2c401200237923d7c56507f602e482245f98e1e383467285f9179d1c3e1fd83f91c4910c61e78ac907a317e404343cf82460214044822f024601fc04280b9079e109470143cf867a048c03f8347010a0a244d840b9810e0f3c30180b903ee0a7c65e81e3041e32921e7c60304ff086c66d41e380a2155412f81ca817305640ad80b903ee03440f184c1067a0d0c263911d01360c1c0398079091209fc0ff8da51b4211bc681854903ee0d1c19a833d06860a241058d6f039a0b7430e8a1313da0bb413c8cfe84ff07fc6a741e39aa6371c26084c7013601e42448dc308de23546e38d2d0972131c2308dbf089a0fc463940b98172034600a8047024502e60688dcb017207fc6d440d1817208641018d98817301dc8318122810f02e40f180871a2e01fc03983d0810f078c05c80871abe01d404183d0810f0f3c6fb80b9002a021c3d78cc1006e361c045c55b07b5021e38780b9012e0f3c6fb8ca119de027c38781f7024a032c2188dad01720174660808701161c6c13f80d0811702e402e808a8f5f02e403c84311c2204946d684c1067a0d0c2638e290912373c183846f05d2284a387c0b90f5e330403c8e11076a10c46d68197079e37dc02e8ca119de027c0ad8e291b9e34fc23782e9214d09fe13f870e8f5f032c2188dad068e0cf4144820104ea26c2218c1e30172021403b83d19c2233041fc8e2883c702e43d780851c220ed40408d5f00fa345c2188cc107a20f3c6fb805d02ca328467780332366027c4cf886d13721c740f186ff024e28323d7c43119820f3c6fb80b90fca345c03f8ca119de00cc3d747e59b5a10c466083d1079e37dc05c87e51abe020c7088573194233bc01990448fcb032c6d6843101720494043843119820f441e78df7017201746508cef23361c3e2128e4e886302e426084c700f201d47088d5f1c5212242378a3087a30f3c6fb80b900ba0f44660807300ee01e403a8d171b5a38446af8ca11c52056c0cb857319de446c69f43cf81721c3c03b8cc107a202e43878077198200e403e8d17010a38441e7805d011e1c6c81f90cd1c9e10c42b2928e886302e438780851c220f3c03b843119811c3e1e780b90e1e330401c87e50f5f36b46608e110f5e38a23f2cdad079e02e41a3833d00fe345c144827513cd1ebe100805d0ae61ebc6af807b1a2e424c3f2470f9b5a0f3c05c834709820cf4263807300f201d468b82891c22357c714848904ea11bc60243cf879e1c3c6604cc9840209d417491cb209e07521e7c0b900f20f3c70840b9992a02e2650c05320c532561a3833502c605a4060805104c603125d1c04701352d3e0b38169033e02140174727843a024a068c1970e4e1e7c0ec81d501a2145c09386fa91fb13e40c048fb9c2a358c6d887af1c5923a627183610d79227e096865f1ad121be7d283aa8eeb02148ca475f816e26ea390c3a503250a7e091805d002a0d1c19a8c950ebe326403e829f10de099c66082570e4232a41a3833d198a0a2c13b88fd03ee1dd2437ccc9053d1dd613b90f3215d0a7e091875f193201f46548c95053e09dc437429f993201f465e822f00fa32a4101805d00fe32d42b981d90ec61dd44748cc1002a227c14f475f82461d7c65a808501060cf40658347051232a413a88fb194232a419e8343195a2d0e18381ff05d22d4a47fcf95020123f68bc9297168523ee091875f196a02146548275067a032c1a38289192a0cd447d82671982)) (q (ReplayFast.packedGroup 6 0x33fc09691e0a583187434f52bf9e3239e41088ef4a57b0aa43388308a56302f495852bb808e098264ac5b119293e8611d82891f9a032c2e78fa111f94ae614782890b024ade03b81f2a56b1bbc1d852b382b60b62958c36b02e602ec85982d8a55f480c17c52ad846208a4955c07720e13e867d09232a55319c465c52a784763fba6f2c5c71bc93fbe1ce8feea54b02f413052a38cee054418552a186820b62810c4e720414a7e2f1919a8d0713ec1cd8683252907be0f78fe303da0204246529d87421bac8ce528f855246e47db86af251d0a1e28283a1050d4a6e1a082e0a52f0d5435d52958bc61b8a917c1e10b3648bc14644ab89561b4a949c5a30d453fbe2f38feea2eb055467946d1a2ea1b42947c2a91f6e0e5c3588e10a51713ec41b52898c824a1e08c82dea50b195c2e786d69c130dac70482d8a50706cc13252498de24922940c6e51fc949c631d92518de234fa924c5c91961491e31f81bb05bd23ee06485d711f548fe365922724c148be84d822ea44f090c85c4b39831a2ce2912cfbb0d91488e0dc82d8a14f06e416f4fcf873e17c4145858520651fbe28290a711e23eec7e742878fde0a1c81952158cae42228cec5e3233948160a9815ca3ef470c0c951f382b24a028f6cfa5109147ae3178d8699d70ce41a08ceaa3cb34348f0cfa102fd475e68691d702fd476e2d18608a3a74994017519782320aac8cb51d182b223c40c951cf834642ca8e4c23b073e1794564909f0b0a3f328e3c5e5019146d61c091b49ff748cc7fd88fca38704fc67951c1a256064a7f5c5f31fd546ee358823f069946e61b581c10c7e0b6a8dac833107a46ce67b8fa4a36304ec7e751ad80e6026a878c67121e146ae31782dca34f18fc2cf86a2a347070431f82dea33b1404370519b8dd619528cbc13523f943ce06e90f2a32b06cc2d8861d1939464e2d19191836608a28c6c61d231710ec845518589c61af28bcc2a30e7545d6195827b05e9442606f9108a2e3059c1558fb4a193036c8645169837e045416f515f896a05e28a3c1bf20c9450e83a801520e537ee1b5825d1bf544c604081f0a25b192c16e41098212046c017512b827a33ca894c2df223f352c232507786da41da88dc12502b943de1b58341059e0982879c0d7005d1fbe83787ef00fa23c2143c2870fde02040c550f18a021b7a867c34106660d1c84950c981aa00ba1dfc3bf25394306156861aa17b0b6c16e805503953fae1cf8feaa17719bc88f50b9881a16ba859c2ab005d429e282813b03154286282815503153fd63408ff4a13f0a2c840828ea033160c34646158d5a406426685830c2a11fc346429384820a4a849cfc5228e0d32840c07d03e541e66a582e0a0c70ab41a6505d8a3e1474346504f9c120b82823c05307bd41160568244a06714141d086e2a043047c0bc501d8be214c27fac67b0a613f063758fe49f730dec7df4fa58e2e0eaa7cacfaf1def03d430e84649cb70dfc0c04e578bca1822727c3990699390e0d98ca505b138b609684f702fd38a608c84649c4b020c0174e1f837608c270ac2a9027a0c2a708c5311c0607ac1844e0d837614c2704c34104d1380e33586750a6137ee0b982d89bef17642ef85309be706cc1184de586d607046e7c23b04c5372e2ed85e10a61371e02091c29b87159c8234dbf8d52407266dc39119b52056020881487a315cc1e8471f84021c7a664c063199136c61aa92708e4b018c39247a787f21e9a164c357059136b62a3918489970ff42654da987e6450a68bc6411a2d36962ab83d6998b13bc662429f8a8a0a7a6d0c0652345367622192469b33025c9244d93887648fa6c3c36d23ed06a602081a89b0701a4894470583361c12153c19b054d1bf60cc86fc8473066411c440b876e102a6bfc35d1a49343627c8d0c99ff0e1c67f4cb186de32c2639c36118e530162808c049af701e45d14d77808a469a6b9c4e9244535be26d92149ad30ffc8604043808644b26b1c35f2449357e10190a09aa715ac6a7c27921ed33ce2818cf29a9701648b44d3f89d2494241bc085106d34ee02c90809a6f0e347d1883f09f234340bf8657024a122a696c39f0be207847e64d2589c24a0a08ec11d02f1345e15490769a2713e44198fa3107e0604687c279246534361c686d29a130d84271873f1f4e05bc8f68fae9a0b0dbc08c864705b9340e0ee907a99ff13d48ed4cf789f23e8c41f817f05da1b4a679c39d01c2062a677c4f10a1533ae1558ca099cf13bc26b850a99cb179437580c899c733a467384cc99bf0544895447b88f605fa66ec50507421b8c09e8ff511e123fe04f803b11fd336e7e083b099b3142c66bd01b0da533162498fb899830e5c8e94cb98a0a0e8436f4cb58c824812658c63b0d8932a62f180c8994b0d0419881b304c53286145828f014e47aa64ec36b23c20b6a64cc36b036647848f94c7389c605c2602c5ef0cda1b6a5e7c66f0d392d3e38c818095930e7c2f286dc946319b486448fb8742141406486df0bba4322478c3a1217922762a887e690db00e49494825806e14ec4124815889e0b1408047b780c6457a265c20722610f4688390b72221031e0b38169018d0a7e16281ae81a30ba40ed40b98c721b1a043c07b02a500d60438603102a00d406887b719720a7c05c8087197a0f446628561099632d41de8b4f2246) (ReplayFast.packedGroup 6 0x4f5685a843488ef13bc23b53d380a208c29e8c6ef0dd6289a4d7c297053226ba9d1c295139d4d5e3169356a6f713949bd4b3b87020dfc59d42c782be03fc1639360a30b0d8439f8fa718e6461405893a2a79f05040f4830ca79b15242a8869aa797044c0bc53c983ca08ba6c9c4e71b250f3e01c83ce8eab0a0417e470f81221d5481d42ffa7561c3c29840878042021a077c2ff01dd0086013802101c51c3e387802b01c54f1e2e582b38c6e1b12077c0ef05654f160dc8099044d0ace30b82b285ef0a941c282f6a787139422f53c1826e492a9b4c641234104762738371017a0472978c38725e147661cb9368839347640e486c4a77f0da41c7938485970a9416550fd86d202e2368c4fb1a6d065e0cb90fd03ad12ae41f86a909561b429dec3550d794eee0299072a77319a4220848685e719a4339921884df09bc17948358b0620d29dbc23506ae1db29dac1e5274d479611186a08623032c188479b872e07741c684f91a06479418442f5854a0dec9ae879b05e94ece1b9862b0d8d4ec61b9834ca75f06dc11452cd8b424b329d6c5a3045d0b2e1ac82cb26c14eae014802301c54ea633790aaa74f04f418653a586ca0ec29d1c5b104c91d161c182a50e89186630c844305654e86189935ca73f17249a986c4a6cf0e441b29366a73b0ac4184539b83ba0e5c7d0539983ba0e5c7e6533787024cda9cbd38d0da93fee7d1883f1ff54bc627a92f08d7f16c430e86bea6eb10ac3044fb39f663ebc07a9374a72b4d847e58d6ea72704f48a0538d86c24e329c8c1b5271f0264118538d908621247d2d2031f494e2e0ce819f04514e260db8652a70f19dc35053858de60ec205cc4e501710b2e07f82caa707011c060538184a21cea07dc22901f608ba836c6390d390c4609286570b9e0c42127c24f20d94dfe30786888af315e4298537d8c721a8a9bdc6390d854de63738ca8a6ef0e5c0ee93770e9e211c68692330cae173c5ca5377871a13e447e817f019604949b9d37319814dd630e8faaa1e30e6c87853738682340a8f9d1f31a054aa637592a8a4070d84901524b855e340a163c73d0e821cec3bf82c68e1b032c66040fb8096492a07bc0f701f61c329b8c2f50dae07442e78cda99bb19c466e536f83d20a2217dc2fb05114db61318051039b153c0e6536b8c5a10f29b4cfa3107e475c1a08ffaa6cf08ec7e488430e963fea91ac677028a11a43ba848c829b053491a5365828a13ec85553638c7a1a8a9b0c35909ba03fc0b7483989c603fc41c535f99e63fcc977535d86f60eaa7e4c36109c61cfc7d38fc89ff70e347fd535b84764d6a716c3851c594d6e97185f31f993f266398fc90d794c961ce9324a6b31cfc0b752038e7e3e9c7d982c31f5d0bde09684f705ee480c0bf4fd587220ec2165cfd505954d5e31e8530a6ab0c5478c52db89c60d8496d8c72a6a7099c1318051230d4d46014801b01814d3e778934f041e083473e534f84163bc29a6c051009e0b629a5c6e7238d40762f5901c99d7372c675534985524d129a3c2dd00aa0b6a9a2c17323894d0e00f801501854d0627c838d02fd4cfe1b7864709ca1b2a67bc38d19ed23f61c688fca0f34cb402582d888cf0db408f907908cd0a4e294857d052600ba99ec2071cf14cee2a7854b05bd4bbe07092eea673173c065828c8a5714ac292868c838b071416f5337a3da1b5299ac24124614cce0d0819f05154cc620690d0a65f0db4810811f2389478e919838d09f2478a996c2d92636072a995c36d02c6418c145932983c214c2993c1e105194bc632f86d69c230aa431f862f1c21430e35890c2846720fc97886a9070a05847d1883f11fa4c84065873b04660a3a0a3c14d028e00ba992c0e119e64c8e98e808105114c861c384f91a1a0bbc0bf50638d5e418a98fc04f00a20b7a98ec28f051216040f94d3386de18ec69952a38c761b9469f522386da046c911494387324a8a49fc93f128600ba83bc64120ed4c5e32084e7262d471698d91c505b1475e27c838d1f4620fc8eb522d873648b298dc2d90ab20b7298cc6570921061e0c3882e9c9f0aa47274e0d823e41dc16f82ad1c194c5e08f8faa865b1d3c19650bd85b6155485e50a7845208c403b8ff08f03045485346d1870620fc3c086d10e754c5627f818aa62719c41854fb19f623eba988c5830d114c3e1ca919ca61b1614344472d8e5a040295ac39525694b6e3a392daa6130e54984530b898a12dc23053098dde4672983c1b324994c1605d91e9005d4c0e2e48dcea59715d496553018886122297fc76b075511ee21c84f708f54bf683a801520c94bee03980770511486e0a0921aa5f30d041688262a3bf1bd42e491df07614a961b581bf25494bde1c886f507614aee1b581bf25754bd637483b0a3cb195c09291e4a5e7085c10d82011e254bc62e79232a5df179c14652ed86c23eca975c5990d414ba622086690c5e4302973d21925cb42e429851e1871a13e48f09232997b3a5c1078e6e995b056c118427f84fe32f410c8caca5c717cc87d8585213d3e861c68fa0a5c31bdc1d852df8866123296ec2a9060d4b6e41e86bea5b3030413052d7906620fc67f52d5a1e64502969ccaf043232fa968c4b1096a10d2967c64b05b54b362cd8530a59715dc37152c9a06241d413352c7869a132405752c58aee1a22961c4f7071a)))) (q (q (q (ReplayFast.packedGroup 6 0x42d4816813d086a417426184b508c240049f153d38bc640cc9af80dd0c0a1fbc377904724162e8c9e953e3a1be4f4e13289aea7a326e450e829913cd4eee25a84c308c1411e08c92049fbf3e9c94b4ad589aa135c2688ad498a331645e48d7f15812aee6288faf15751b8e3718fe2844f067c1134eb78aa6411a3f7c6eb0dde1b9c1d48eb7032613ac2f185010d5a05941d09033214223c485a813f027a10d482e840f1fbe0b7c0ce87ef0f020e8485085e320661404478813f027a41747ef82df09d642d421a840f26be0e840b286ad033a1fbc0df89aea1970dac94181b31b9e4bf275bc3a90dce13ac30386050dde1bac2f185010d5a064c0c18b9f01c2035c7dd90cb2716457c0ae938325063ada475c53911d5432e0c980d703064eec9c190cb02b94eee0c990330d5a13ac2808fbb07424e8c1b582671f8a0d048af93daa747064c9adc0e1135d4b8e1a9835106aa2a7235cc5bb0d714ac60969252a55701e492cc04b01351d263a4817ea4a713cc92c817ea423268405b8974a417012c8d6513b8d5a0aa489d5205830605728afc115020a43ca827c36b00a6015c82750fba5362672371c5e30a021a0c1cd83ef0d021b8a4d8c9b118c942ce23f842ea13301ec03e92dc8b7b4f7c2de4eb78dd642625ffc29713b518564f4829713a5119e26a84d316590ea62f18eb70752119c37586070c2a2ffc261811e9f17135494b4ae39c5a282a12ec0bb06da058c7e28ae304ba4ac208fc4e706da408408f908b1c4b118432490de97ff0db481080bb023a058c28086ad09ce3eec08f90d1086a13345ff8837087e0b648c8819d1af638940ae461587523adc1b686ef0c0e178c8108f8b0c2a02ac02393d28c2b178c375846707523adc28084e702c610d430a9099a7a240664ed829713e13e2e9978f4386720d0414789ae97ff0d0419c85010d5a43445ff84349e5710ec868841f09113ade0b185010d5a0ea42738fbb06da408408f8467031a3adc86884cd087e3e2c08e8f2b073e3d0a7c5c43f21364d0c9024eb786da40840b185010d5a139c7dd811f1d6e0474795839f22e23d0e7e291089e574b3c83a4eb789864eec2304bff8dc6418c80c4ae386da058c3aacfc521660d321d4c111031a0db437386eb07521d545ff925b15c613cc28687e11f4e4f5a599c7950a191d563aa85e3166648441d486ef0dd62ea65d488cc9c5f49f45254b33822214042f1875508ce0db490590fb051a16147e98b3303e5231e4638bf989e614321d4c11106da1b9c37583a917f22ffe0d9924d05b232942e3909897f31d542f183a924221bbc3758a27175327c414c89c2875304442f1875506da1b9c37583a9073e43ec9f1828e966710d49a1915e8753143c3f487170fbe3e8c3f0860702221b9c28085e30eaa496c233818d0dde1bac9058b4901320f641d48a0b17522ccc4ce84f3070a05fc1768bf917422ffc2528bfa97f309e479592ab1f152cce59992e297533adc7a18f3504f22fe45fd83c517f90ea694d816106fe2ccc2888ba9075227c413c8271052e38bc3b682e713992ea694d837f24a63d0c1d5827906aa2ea25a4c36d046208bc0dc8fe3086a12d40558178935f26bc4f293a316913cae13c82751e55482e4d793d08a4706740d185228eab1d5423381630dce1bac356920b073e4d6c7da8de50366426492653e386824f6a905c6e724b61d540658467031a0db437786eb0c0a4b24039807d24164f8c466911b0a5d4f8e2978b33a7c6346a597cb3309262cba9f1d3df07120e145f552cf80f601cc0ae452f932e267414c89928a4714bc29192ce8eab1d541cf83790196119c0c686e70dde1bac92d93e3119a446c5715279852e49e29f1cd1b25364b8e50593e5160d4a6e4ca8297132d446e279837f169d2b8e93e89a28b7b265414d8992806700cc2de48cd98be126462748c796562c049108b3c91772b8c18b8b04914f0e2468d47558bc60db435681631f8a032c233818d0dce1bac08893e306820aac156929b0eaa0a2c884925b25c61484325924d043e22ec88d88a69177143427988c6914f1f7c3f08fa31f4e229c279817c914f22ec453922111991d56375875527a249e414b93e09e2348844d547558dce496c37780cb0dd63c449f38a0b160e13cc3aa53e7a4b64f7c4cb4f119e22282c9f2c3831a362672788d3df052e2c025a4d3e516913a967888f431e6a3a9473d803f0e3d4f9614a89b6a537178c28086e3002e007400a80e305164b8c2c281b901324a6c11853e38222178c28086e306da1b9c37593daa7c349f44ea525b89aa134c2688c7ca4a70d441d5935d06fe266a89fc4f309de2cca4d8c49318bd1d561c2925a88cf06341b681630bc6140435682a907360d347e286e30cf61a049f1902109ce3eec3aa8467237626c2233c36d2042119c9a193e088cf058c28086ad09ce3eec1b6839b05520d3481080a90bc61b8c7e284c3081a3fd4122864924a6119a3aac2a9069a02a47e28755060e4d3403d913ea7c7178c280839b0dc61b9c37582a906da04449ed53e18bc614041cd86e30d021a0c1f78434a7bf13cc1bf925aa7bb130c21a53db85ba183c896d31b225926c61b68163023e4084273825d1f760b843248530935f26bc4e4829b13614f661a8835513b94a6e37386eb0bc6168430085310c96103494d85aea7af297c520922113b5) (ReplayFast.packedGroup 6 0xefc82390210869411e7f18cdf106d40861b784b5081e1b2c8d882d702b939f60c78e7c9d17140c66f8fd321c210d273ec607006626bc1ce902d1ceb456464ecce913852a169a281788b7b009c00c80c2887f0674745442986d6098c8a38266852b13a436540338bfe00ca086c85b052a217a043c3811b7d00ce0198a85010e181408680df01b239f421486f7087d10a612f83a91ce90436043860502190bfe8058c9c821b00cc542836b259204649674087950a00cc1d484290c0a181c21380870dee19042de88a70325021e99f86f906c6021c06f839103220464062812327d6411c31a86490196057409293f305fe038c117823105020b44800930b0699038e08681530876121c41680e285ff046415491f305b24cb46a5801d2616424c0f580e39ce2264a056c4d509a62e32043d33f0df20d8c1d6904727a619241ed863502324cfc8a188a727d6032c0ae92cf26160494071812320424fcc056808721720d3421d82ff05a2121c2c28231269e264a823c11905be402e8008464887f19040c9811921164934232843f20154086154909901c605a4056834c9d4b04340a94add89aa135c56e4e7583221be2727c3410552427a5e5c3611795043600c82ab021a4cb2542d0470065229e1b6902090a7097c3f7c18f0df1148606081bf2541129626b84d3130910f64bc8985132212944c743d7855a10f2142c1651c9d097e2e4933e8237097c92640338a421bc437b803306d6229c0c9811124b610a43028607084e1084967903102360674131411b9be6064c08d836b0222468c1eb90312592099c0ba81110196057409293f310a604440ae80d902c644243f7917b105e0a144638aeb092e2ba2463d2d3042e086c6e642859c4e32ec674828515d1229e29086f100660dac302818d09d6229c13290692146215a453c0d70a0605941b5819d037e030413383491f764eea290c5210dea496c019836b01960ea438091690322181430384271cfa432c96492fd00f601f41338341114e45b424686571ce22a145cd84f119aa143459e8d090fc1229e2878ea50fbe39d47d188c7114d45b6597913f191a1c6447e5169831e148273ec36b01b208ec8bf826300a20302290c0330a42064c088836b07521be42748179017a172436592f902c61a3c0ae82d9259e0674964842908423eec37180f12211215e1b581bf22d24be416c45218d1e00cc1b58165031a03741d486f90b92481473e81152146148429490692506181c8b68e7110ad49e61a9817091d723ac822c2851eb20fd47b64e8b8342098a435c3f31d150a161fd84011e9d062626984d118a900ce0c486f10dee0ea421486050c0e109c92d80330842109c21480cb0326411487d92270642089c117823103760a04142885326550c869f489928067063427580c501c20594902935b044e457c4358fbb064200ca917c5550b994116279911b0a1a1f7c3f092571f4e31c45e6922118b516f698f90728a5b04942464321a4f221720c4c3210dea16f4917819303120374070816506de1aac303822f27ae14a42968ff1208a41529ebc19302ca39f28bdc44322f548fe4bc829712f548be1b78111031a13a40bc9073228648bc00e801b0f021b0491f432187520c829d1cd7f23a71cfc3f0850e8e8f496c3a345bd81960ea419086f5274606342de88cd24fa20f488d89a28b7b20f42de48c791fa264a41ec4d309a228ea190c0cb0df2063c0c88d2506411d1e39f87470fc220f44634d25a7ae4f8493e883b130e28ec38a8d7e8643496c28787df0fc23e8c39f93f51a3623f41908a4513be34944c845bda3a616f44ce838d1a354fee0a292dc9cf73c444ca4701a0020f5c380855705bd33a6674821704323a42674ce7b04363d02019ce0b19d232ec71580331c4d39d610c8e74a7f3152c2a782da8c2b185450f44a589e21292749c20104363ca2475ce731d263a2c74288eb1d21318626a84d118c1211632f8c6485f3211417c53bba2be4812827c9df13ea0a5c5154acd89ae134c2688acc96bb01648274ad9956a4b0c56c48a796ba229c57852f986d64be2979c2ab02a53236646849319114a86131804f2541474e4d693df14551ae64d68a6313be291427986b8a32f0dbc93086caa14313c466c4e098032428208dc11b017a06fc7044e7d832606249028fc522bd39c69798e75040608647384e75a5e639d40ff8e7c9007147c40150a180b245340a947ef86da473c16e82db033a0422308c1630df21b8c27486110d951b8e0b186f90d1e13a426643a98dc61bbc1d4919723a11b8e28085e3232e42843f786070232089c11782310372400437193bb08691b8e08c85010bc60efc04288370dc610ec8bd839f23a54b8e97188f2a7ef0de40929252845706740cf822aa7eb4fd44ca4227833a089a8cbd0a10752181c8cb80a701824e0c0dc8230a32f0ea4303860521421fbc37786eb2506465a9fac9751afe26829f9c4f30e3205f28cbc193030603848cb927f27160264879901910d5016e0dc805aa2f70aac8bd43c38a3a0f0a850c3a90dde42840c953f19fe60a329f7c26504c641a41a0934ca7c740049f153ed8c920b6a9f5c4d509ae134c56853e9932a0a6c4ce443d8c6a10f29f3c4d509a6290a9f2cd4b27c7118416b845ea7a7005c00a80e2a1431fbc37786eb0bc614041d090330c0a4d7c9e990a111e2)) (q (ReplayFast.packedGroup 6 0x2fda308c2db0b7b444c16c452986be1aea240c35d02e110f60a290e688470464320911f25110efe8da922086030d745e542ff85a624ac249892685af06fc16c42d3892e12644a7425da5fe05c2115c10522f507b627884f309de2cda0b6c4f109e626b20a6cfcb2441047e39f8c7301620dac13383411a1103c66848c7306823e7a071c4f3071a3362041c27911f900ce04180330bfe18143038df301c61bdc0788c67023e4b4405593e31c5e327208fc6070bfe00cc04180e31fd237cc3ba8e710dee270a078c19101c7181c0418df306d6181421f85ff029a00cc1d48193173e04440ae8857024a038c96880ab02f2047c380816d0de2468c92d822b01e20a3411d828f17520de430e81ed04ba13cc3a4425d9346124c4d241ed99d2143c92987e115ce3f7c57740f1832604440ae8df301e207b4739422b815613ec1df88ea83db37cc5aa82d70102231c0f8852904b905b6380819306d604440bc80bb02ba215c6f9843f0df21a3c12292f91bf60d34078828d1f6e02040f98529005e45ec73a40f1874605141808b5481c705340c9811102ba04945cf8607010637cc1b58605087e17fc01983a9077a42d407186f12022468c73e925b106e0a3473882d70a5e2e444e340e3883e108c302836b0df21a3c371825f09d212040788610815313ec2444083829a00cc1d480a9023205742ff86050c0e4cfc07186f70c82064c8c58d8706da0ce404140e38232057409286f906c606441d693eb018a020c27d843b22f6050c0a283bf02da4b44243846327c6195c31a8231105a39c45cd908f01c505b627d816d045608c411781b91fc64cd4017416d9fa639c45cd84f10a1a1f7c69b89928107020c96880ab08c6118432483db002a3822055c4bb27b9020e85a8083106e08bc8068ea4815317fc303814d0066181405586f7032604440ae80a925d213ec0a2816d03da3d0c54241ed877e044411593ad1c3e2d24913932882db13ec1df92e906da4b441f584850d3e18fc3f782d9033a14c49138b49135d02a60c9811102ba0db40b692d102f24d0c2de815305524d249118d87263608ac9d680c30c5e079401580a925c905b641b822f16d102ae3028607029a00cc1d480ab03262b341b186f5075a0b4c27d83bf03da349407a8ce902da0b3c11889c283db2b340ae8125028607b430e8d25087a26a45c886b883db031409182df05ba0d041a292310eaa06e40f68e7113850b4e56682ff0c3a2b64092815d01ea0b4c3a34ad9959a2b64287843d0fc21ae439f8b9127e92b665978c8d227e0e343a4c7490a190bfe56682ff1cea08c45d480f5059e1d1e0b68b2f191a44fc3a3850d0fbe475c56c416d8a1e10f43f08d090e7e277452180b702d92ea60ae82dd01020aa497941ed82ba0b74040834105524c740f642ff9ce208bc4e140ab8e02058c1b6819102221a3c37c815d09d209140bc86450c664d0c2de8e8502a613ec2408435098602ac2438051105a08c417f828d17513a161b6816305524d24911822f01860c04054910e9c4b161c2984c0f9816124c6074b91871a494a56ccad91f3205b25c3c7e10a192a161b6811115091fbe0d187ee905f389423147ef86820ab497245039fe6121a17fc28d105d079e26984d1170d05362ff81e70fde0534320860502320bfa0a6c1e70066140c3f786071be64a9c37b83bf06d61c04302843f16ba053421a84c311d639cc9e88499092e291a5aace7105ae20ba475d2e9090e19cc429482f91d64f420a6c1e70fde00cc28186070e0237cc3028b5d06d610fc95383bf208e39c473e814d05af0b5c5bd849316f90b5e24c84971721053601981e70fde4a9c8238503077e0dac37b86071be61c04302843f16ba39f40a68e71083e1bc492d81650752271c27885070fbe20fc5aa86570d3e18bc429855f031a319c27581bf05ae05748d8882f013a344453d8da69cfb4ba41f5885296bb18fc73e43d996ba0f6273ec1c10ab9214e298823f25cd1fbe0f383a910a61fba633c36b27dd1fbe0c780330a060efc0f3836b07521be42e487ef086a103c0c68c670a420992739d3d1208a21aa633c19d037e40820a6c2a90732053496e47ef8066079c3038df321c23f4c1468ba90fdd21ae742886b1d211fbe4e18e931d22080c73941e78bfe079c3f786410a0600cc30390111cfa319c21a4e7da16a49fa633c11915751fbe0f38c6707521fba633c605267d2aee26184b508c5079e30281e685ab0d740b7424586de1b2a0f3ce7d0de2063456a8abb0b4608c40dc8e1f045e089c37b850302ca00cc1d485ff077e432c823843509861324206840f048a319c31782d705a20b54298834d03ce00bc0c280f298cf140c823843509861a7c32b906f228212241bc8e8b18ce14343ef883f0da6413a745d04f1d1613c48b4cb33108d335e66b850ca28f47fc3ef4e8ba09e314e2789216957739f4378818d24b6181c2ff86f700660ea45b489af26be1a7c745861d1576314c3f0850d09e213bc5cc4c539f4e26dc94b89c4957733a462984f10a1a1f847d391471576126424b8c5ca28f0a6c94b89dc98a7450c629849918c5450e14d89dea1c30e649c94b69851a26ba5aad2170da62da41c18b54a1170ce419782da9cfb063c73e8607046206e411385ff00660ea437c908b2197140c1df8cf3073a49948d8508b846206e411782270a06) (ReplayFast.packedGroup 6 0x65e047903f0f3e087c0fb833f068a056418381970ace357c1f3806d222242bc6838dd51b92441c2198dc487cf1abc25f86ad098a355467e83e71ad6109c6ac848900e21a44857857d1ac90f9e6ad82eb21ba075c6ac8277086635920cbc21f02b2023c81f8d51032e2e8c6d1806f07cd065e0ac821f1aa2366c1a2833f060e07dc04785950ffa3fdc41084bf098a065c2c18db71b4e122c23882ed186d065e3b283bd0d621abc0ce85710a62367c2ac8db5032e36dc176860d0cca11c46d341978d5e1ab40cb86908ecb0ef435886af0d5a06742af85630ae214c46db8d9f0ab21a446da819788d6369c225849e811f089410f81f70fee16546d587a3032e383c0478225043e36ac13b8275085739142158d148ae31ac4357819d0776156c2984197844a087c6d586b1069213241a584bf067e12dc262819d077a345c6fa81971c9620d42ac81b71c4e117c723844b091e00fc676909b0512345413a8c02832f089410f8d171bea0ecc1de8dab1b9a07dc35886af067e0d140ce86570ae20bac1848cc90a6214cc2aa85591c82391c30681971c8a1d946e3c275086634523b2cdab05d615c403c81f703ae1d943eb866508d642520cbc2770b4a065a664cdab05d60d2419f857f1991345e1de8dab1b9a1ac41a484c90d5e0d2c25f833f096e0d140ce855b106a14c472583090afe0bac664c28b1c8a09dc5f645f99992366c2fc8dc099930ef435886af033a3324298855f0afe425c80a8dfc99a339448828df8999315542ac8cc90ace412c6da4cc98fea44bc7294ba38aca159c6d14b5b91aa384a418c8d51ba1205e46a8e2a9013383c6fa83f5197d1f4e29c85371bfd1eb62b981f91b063eb43f2478d80ee012c10f809a8e3f1bdc7ea470f8896150c31442fb86820bea305ccef083a4d7220ac7990f3a0f5639f8fa70f2a07c64188fae82ef0954106870e811b07ec1e840318b4600c202fc3d50f5a3a3a02cc42b1f1900c62cf86950aee05dc00e80150036017c02b803103e207cc70186030bfa090c2d78abb202d00c634b808d02ee017c02b804d0d2a016416f805300620f6c30185fd04ca334420a860b1d3a3a6416082551689182e30583f900ca3e3c6e38eda8c173c9c38f8f7e882b39bc78683f91e110f6e95f820503f639ba02fc177011a1a5434b860300be0124023804b08ca0b7c13283db1c3e10521edc17700be011c301804b04ca1a5402482df08ca006c00e808d0d2e0f6c20ac4150416182c3b8c2bf05823b72305cb65168a095468b43db8b3e15dc2fe86030d2e43a42138669051a107c29885af06760ccc1d889ae80bf17f4301808d0d2e0f5402f41778c06167c34b81770c1617f404683db00bf1dc43d684270f1a387c85a805f0fa60ffc01c8f2d19923bb23e9cf671ed23c842d281d88f5b3d5c1ff8f728f1b3b0c1ff8ebc8ee317f404686971d1e3a6474d90b5084e16947348e6700ce076470f8e7883b309e40ff856d03b21e348a243db87b60f561ea8e9507ea3d7a1eac3f107f23a220bbc08d0d2a1a5c30583d50bfa0f840bb83f11ed23dac88e91ad1cea056c14681ff04ee1194769844f16b505de7c78f8d02ee15ac88e81591e5a056c77682771db60b0c81a47238ee20a7220acd131e190f56305808d0d2a1a5c1ea91631eae3dcc7c0844b0bfa2e8c03980771d7e0a34793827503fe39c45ad43d58c161a5434b91631eae3dcc7c08eaf0a86112c01f86030bfa3df47bf90f5082a0f54404460b8b3e0f6a14fc2e90fa505de71c8e3d03fe082c796916f1e1902362cf8697011a05dc1ed8f4500ae013474083f919a23cfa0bbc697011a05dc8938e8082ef05dc044808d215a44920bbc69702ee42d479f41778d2e0a7c0bb8f18853f168c7f941778d2e44dc100806502aa442c765408d8d2e3ce47a286951e9a0a7c7408d690f5a1c8c01c8177011a01940308f3f216a3b7a241c57320b10a7e0bb86950d2e3d3479c85430b46180c2fe8f491e9611fc14f8ea688ff105401f860b21e90a7e0238d7b235a3cfc75c90cd102e354a0bbc6950d2e3d3479c85431e8a37746f0857707fe0fc47408f3f084e42d48748eb91dbe109433b847f0906019c20f8f4b099a3bcc0fb822504463bec78c90af0ec21d748c787e5053e3a9c1238ecb02ee0312779c4251e96109c75c82791af64adc3018ea7051a3d2420a89e89d4b3cfc1f88f389d2709540d54e9184aa1f92742d057035d39fe2498ce69cfb47b490b4e7789e245a490b4e759e4e0fc47904e7389e6143480d8d0c9a2f345c7c94e7182b61192736ce711cda39fc0fd8e769ce339c410882051de539c677c81fd1e290f563d583d499af13c466b4e1f906e19dc7e94e099e8a3c341088e949bf70cec1d84d2586c6422c1d84d179f12112c7b34d139e120fc47814ceba5da43140bf4ce989e20d5428687df0fc220fc7d392170d76336632b92c099430aa48d04c9d855a33aa633c63b04892f2e37990fc97530e7c36e4b91869e25f25b4c6f126f52d561ac816e904b0e2c8504215842a20923d3c0370f4d0c061a9830096930dcc9e34b378d2641aa577c36d1a2d0a7e020829e95cf036499a45ed8bda489a56cc347006a16c419a8266950b4ccc650494f89f2495a475c12522c11fbe04c927a8eab0e1c5f5425d86a609723a3c37d1a251b8e27891470a151ae61c0837d06f6))) (q (q (ReplayFast.packedGroup 6 0x1abc0ce855b0ae2383c2a785750a6115c618f8075038e356403b8da3000e0cfc1a28571040e0ba418389b48ab70c7c19f807500ee001c1a2855b07ee15c41838da7040e356c17489b48ae3071c219455b863e01cc25f807500ee071c00384c90ab615c42bac575086915c619f8349051234546d582751aba36ac19f8345168637322adc31f004a1ac4357819d0ae214c42a78df509070fc4713431f800e49620e3c1c7079a0c7a0e3c1c7011e20d46fa808f033a156c0de8dab000e352c1008482906b071c20190011be10fbe1758b70863f071c8008cb2838f067435786b1077a071c298855f037a0c7c2008539079a32ac2138c9b040620046af43cd800e4aaa0e3c31f07fa10040e380791975071e0e3804b1975071e28e83ef084e155465d83bd000e0d242648337033a35ec0578267005e08ac0e3431f811e001c41a8091a55632fa047c19d0a9e15e2045c27716a5001e045808f0442001c04885870ae20c7c1e68cbf106b0ffc71343cd88020ff465d431f996637d42018df08123001c048808f0442022c65b8e0f01d7100c7054007863e023c1108091079a383c6e2800703ee1ca470b80eb22091ca62ff8e228e4f055469a471d80c220d2250c4271a3d0f360fb808f0442001c0ce81bd0ab20f3418f4413884a39621e6c8ed0072391c7138729091d0c7e18f8007011e08840fb88ed1be90c7e0038091011e08840fb819d0ab606f44768e0e837b1ac435783bd1c4903ae3ff909d0e4d001e048808f0442022c35886af033a32fc65b83bd0b0e15c429885330aaa15640db81bd198607dc6578ccb0b2a1ff47fb878b0ff21e9465983b3010a161c65d844b091e0f34003803f0826325c2128cc70ac207dc35685cf0b4a431c30680eb1fe20b9418f83a51d161282075c349067e41cc1474091811e088404581f7012232fc2b2871d197616543fb903f01d632cc2b88585199e11fe236904081d7022c048808f044232fc2b281f7197609ac64f80550e3a16543fb903f220e328c040819d19a618146618cbb197e15940fb85950fee40fc8838ca304d6327c0758539066e0cfc35586ad0bfe331c866847f1936325c053802f126a24e449892e1123224b43dac4d519d11c7604782210116024465f83e587ee32ea048c08f04422e8c3da808f04422e8c03280910ae216147258e270e0e111c8d7409180ca2e8c04782211bea00e4048871b207e1c743d283e51c4e35a41818e471c961a4c726409183ee02421f2c0650e3640fc1f290d71c950f96032890f08d60f925d1c3fb0aca01940fb90b094f71abc3568585060a1a42487c6af0d5a161434348278d5e1ab4988442b87e6010a035c4251bf9000e031806b1c1e10942138e451a2a15b4857876714f64274001406ba2b601ac21547b587f2389a241c5710afe39141239298811f022c047822e832f1abc35686870d1211ac1728482811f166c0ce854f0af22e8c5f9808f01161ac435785710a62065c2b9c6071c45065e25f833f0d5a0d14262819700720fd43da83090ae624e4487865f090e24aa2b9cdb70ae6209c73282770bf639723dac19707ea12dc26287b50d2e1a5422f89271c7a112c73047b58d5e1ab434381450d11120e8338482832f07dc35786ad1b3e15cc3da8e01188a1a1c344846b05ca065c85f90b70fd5311634b8e068f6b367c0fb905f0ece1ed41818df097472e8c0458cbf186f181c66945798d621abc1de857897e72fcc6e085711746166c6e64bf3811608bc0458caf17e637141fa8d9b03ee30dc8ad8dd4986f17ec6f04bf38d621abc0ce83bd174637342a785789747022c9484841884a331a41ac401214920861fd84011bd1117629a858e8697389c1fd8cba811f022c117859b011d076670383f519a5023e0ce8345067e0c1c045822f0a9e023c35886af0ae214c41de8197097e13141de8491068a0cfc18386ad121e24ac49c81d78cbe376c6db82e91ad5065e0cb8cbb1c160fd46f84197832e32cc1fc8de8832f0fc41ff8cb6811f1ac435784bf0d5a15dc34892750a61022e35884c9069612fc25b819d043e023c0cb815903ae022c1de8583106a15c42aa8425084e07646838d9b1b9237040348dc283b307646d38d5b1c6238ac2b390e304ee21020ecc3fd1aae367c6fc8dfd00da169421381d91a15022e025808b07cd10ce6e483f71b89075e0ac8197011e087c11281f703ae12fc262849117460d1419f830707ce10cc70591af1b8a368c6ac8e1d05d211c48488c451a6a117434f41d7843e05640cb808f009607dc0ce8079097e1314245909507de14742af83bd069213241a2842702b603cc01780af21be075c1fe8e011aae367c6e08d3108e242423b2c4251c61075e6d38dc91c6e38c46f882eb04ee14e440081d688670fdc6d38dc91c6e205c03880950a6a20021f3c3e707e60fdc6f843e79c160ff46f4430f91aa394a0cbc159044a087c6d58dcd1aba07dc0cb8e0f0ae6056c71391211a79065e112821f1b56023c0fb8159032e36ac6e68d5d07ce10cc722856d02b6389c69e909108d611c41878e4a87cf36ac6e68d5d05d20d1419f830706920a242128e4502b634f41f3856d212211ac18743e79c4e12fc2628bf30916125c5f8419784ee0f9a047c225043e065c0fb808f0f3e37346d587650fb705646ae476580da1f6c17490af1c1e07541f3cdc71c89) (ReplayFast.packedGroup 6 0x13cc2778927116a24ac09f91f082ef0eec3ef87e10e7e3e9c0bb92ed18e63ebc47480f50c3a11944938203089237c40f142079f9623a2101c73f1f4e4bb42288fae83c7111c271816b02be1acc35383bb1bda13ac7dd892309da10443bd41cb888e13540bb82ff0fc2143427684f324ea04fc45a41779f4e1cfc1dd8faf25da187407a844f08ca249a075c54102ed024e307906f060a1a3434886931fc902462a280451d0a1c3a026cf6d057e01041058f7b02b23ba4026845b0eb606bc2a086051ee90136072804121de20540808f511ef2111c02683dc811f01141e9408984aa082c81d40438ce6121a001d001000500fe8838d5480170d847df88e8800f080c10c8d9a800b12243454003800a002c00180071c1e0f3465f4007811e32dc2fe80911c2d000e00580050006383c00285728007023c00580eb000e0d2419f803f040e000c6d5403f811e080418f8daa8017001401f800b00d637a2005c03f0016001402183cd1081002e01f800b000a010e3948e168017022401f858b01d6001c463800b0ace158c04987a50b2a1ffc84e80431b4e38dc38e8ff31ab5024e2c58089118e03ac899400b8b160224463800b0a6a03ac7e8858b0112231c005853501d616443ff909d0eca010e07580391ad21e84049872523961284003819d0ab246fc0214093800e37046e48dd70f4246fc69740918096173c00384c9097e46b421a403f800e00fc955858b118e001c07589b8808706f4695403f800a03ac6f4803f220a1fe43ff87a5213a024465b80eb0e3a35640498e1900861c9a049c007237e34d43d08e0a812300146f480eb000e382c04887a1237e34d2048cde91c32010c037c15b1a6900fe00282191b89002e002800b1c261814711400b81d6001c35886af033a0ef4047800b1bea39040f1855519da06f4298803f1b56157c2bf8e4504ee024410080632331002e212800706920cfc0058207000e080c10d92ab1955002e1f0806f0126002c728409381d6001c88287f90ffe1e9484e800b012600e401f8cc31af633c2049c00b01d6001c04981cb0ab2394c2478e2a812703ac025809319850f86075800706920cfc0ce8df91bfa15540de8d9f07a30a2c2b8406f81d606740378cd10aaa06f42fc406f8fee1e7c0ce806f1ca215540de8db31abe109c68e406f8fee1e7c037831f800e0c0e1a4833f040f3fb43ba406f800e0d2419b833f051601bc30282671b5e35ec13b87b7198501be07580071069002e35886ab245d00160758007085600140058565040e46fc037903704d61fdc81f91071a460c0c6a38ff320b634aa181c56508fd01be10385590d5e10ac00391bf0016159400283e101d61ac425f84c5033a34c46e083030912355c037846f220e0f4447187b31b3e14c439b858521b20bb47004303840e15642158007237e067407580051a620564659806522161c6c81f88df06063802103c00b0aca001421580eb000e1abc25b86ab0d5a13140ce845f0fa6081c6ff85930fee1ff481f878b220e355c18f844f1a62055c659858d06061fac15a8e0108d6370446f831d0a3a40ba18fc4c5096e117c075800716f5081e0058005085621b42b280eb040e112c2268ccb1a8a055c81b8d670fee40fc88342078016001407585651ffe36a2005c00508560c7c0758007096e13146fa800b08be391c2258b7a80170c7c6fa8005085603ac00391bf2616374c69e4005863e231c215831f01d6001c00291bf040e126c00582191a5d126e00380eb063e10ac00291bf0ade081a005c0eb000e0c7c215804b000a46fc8c382b5040e1e843d1903f0f523f84876800b2219081e6fa8d3d089a05646ae846f22ce144c7eb41c788da1f44383400588560c7c07580051bea391c3ed854308de3f5c099c15b1a79001600282191bad00160028133085603ac2b282031b3e112c8b34133800a05646a882071aa9001621584c5096e117c002831f0d3e086425f83e1098a121c6ed81c71b8100162b2842b01d6001c7f98005220e126a002c0070b0a4adc17284c507c212fc2158ff30912195c07586ab0d5a1ec43d987a50e6e3fdc2a7806f0ade112c2478005026515be10c8dc08a9f001c7f9849b84323552099c46f190e126c642813309aa39ca215c0eb000e15bc2a7890f1be2372410c8dc91c6e159489787f90fee1e943cf903f085623b469c8cbb0aea369c7f991891ab515d68718574921f0c7c71348ed8aca368246fd03f0d621abc46f85310b0a416c6cf454f8ade38dc71a85590a9e1a4c71e458d97062dec3118b608adf15bc32b831f07c20ed40758007097e13146f88e27090e372429c82191c4e16343fc86570d5a23645c28b7d1702196435090c70c0a17fc71585a51c6120866e6865707c212fc19f8345098a3574248830b08ea0bb45b7457582ae356a2a7c0070d5e1aac8df930b0c950c7e18f8575000e153c2fe80eb0d620d24357833f033a181c41088df0a6215ec14588358ae236f2410c607104215ec1008dbc9043153c07586b10d5e067443885308aeb17f43038e5e8ae309dc5ab431f986e0f8400384c9097e17f49058434838f112c2368c8281d70c7c0759001038e181c0ec41c7838e15cc075c0eb063e071c1f2ccbf1c1e0fe41a540eb863e071c1f283fb01d50f961f28cb68ab7208465b83f319650c7e18f8073097e00940e386b10992)) (q (ReplayFast.packedGroup 6 0xfc671e8e23011a06b40018d971bc2082c53d8e6508da31d48f28b7c835b388c71e8de10006365c19b84bf068a13146b6848908de056c6a482d9057e3062046c01d033e1ac435783f707e23934703857b0a9a14c2036ce3d0006365c6f0820b02b235b40368e23227a02343b0875d035901b600e8d6d00da3784174833f068a074418386b10d5e1ec44138583099600c42cf890d0a61132e0e88e3d0006365c6f0820b0d62393411486a30996235c3ee8e068f6335b40e88e3d0006365c6f0820b097e1314732848b08e2403c11488ea835b000c6cb83f707e2393470391a911aa33ec0d68e548f5b000c35786ad16a62fb4956803125891ea619f83450cae0c2481e47a3803a0e5c11d82a91f6e45c40b48ad9269a00bc84c936e8f430d0419982d88f1b007406381228ee70444906460b869e0c4c305476b8c7649323b2c2a70e751d8e3e287be8eaf195c662441d89ae33bc20e87308e934f7c399c2790dc51cc61a981e285f30a9417c472b871e467a2a3c3950a8d1ca61b28fd48e4f13c4286471d8dd2408a38dc6f319611c3e26a852883f33bc4105820f03f23c4a00ec01d10e11c1e7fd8ff88bfb000c6c08d790896363a2fcc7110d7915c61a485708b233bbc1008e6a8b1f0d8c8a9457584aa3a821f9ce8907e63a3a2b9c0cb23c50fce1f98e968ae3000c131456f86de48722adc55b101115b692f8d7e8ad70d7412b81708a9f000c1a4833704c5151e1b492f48a8b0d8c1d8454396464d822a0c6e521e114e6096847a8a6b187422445138a1213b63e087e28943032c88d449b883a0eaa247c3a9233911fe7d18e2c88b718ec3798d3e88a30e6470a444d8b9235ca224c3730b921b12215c37323cd10469b087c908ad0f8615483ba87bb13941e6c6f50b9248da1e3c6f50fb10f0631d8d3e877b0dd40bc43bb8c760dbc16e42d385520e6c989429f8ed605ba112c2a9040f0e3c183411f87024282069c6ed261d01c61b18395076101763f08fa71add01661cd92bc809b1904714402b87223f32012c8190e56034a00ec02b040e0fdc026805d07ba009400e83bb013607dc08f80590c0a17fc7b08f630ad60564038815b1dc63b4407290911e3e087c78082550a820afc020903b110a1d6424c8730840f0f74012801d01360eec02683bd1e6607dc1dd804d077a047c7a8805d07ba18142ff8f531eaa14d42b0858f0ff2081c0ad875d1e363b3410f90391df9081e1dd804d077a047c7a8856707ba05640388ee12122056c766411f8c0e0172026c05d00560ff41f883dd077a009400e815900e2026c08f815b0c0e07dc7748ed7009a3c1c10f8f25212215b42ff8f76823f00ac02e860700b101761ee8025003a026c0158071023e07dc01583dd077a0eec1038f5707fa05640ad8f7b1dd63b6411282231a2639d415f829f00b9081e0fb83bd07760fc41fb8f6502b2056c1118ee51da61dcc73a411f877a0eec75240718056125c23583dd07760f04169896502b60f84230896709ce047c1e64059877601641f883f71e6d01661de83bb1e7a0ff4799402b878e10ac1ee802b044a3c34224841100e20f1c215845103ee0eec7af8f891d22081c3a98ec30f3e42bc02c4411878e0f74215802b04463cb21e3c6070055081e12a87ac80571144224842b03ee0f741dd802b08b63d647608f830a7e11342ff8f850ad6169413c8d53040e10444078f29078e1d7410f8f4101123c2a22dc02b08a211241dd83f31d763d6c23f83bb08920fcc21583dd00563aec2288f5b091e3bfc79a875708b5123e2b281f7043e3c746c1876308ff20446a98f5d0bfe3d7a208cf830b4a07dc10385d51e52203c10f88050822436a015c02507ba1144224842b03ee00ac23f85ff091e0fcc7c28f830ad616941038f29043e3c2c20887e50ea61d5c40688070baa43d41368eb120ea06349c142078ad6081a247c3bb07ba112421581f71eb23d747ad85650b4a123c3c682071e39123e1dd8f5903ee00ac247909b27060dc4131818d2099123e1dd8f5b1dfe14d47548baf035911fe228937488b740e40ad8ece88a3180c302844d9f0e0eec22483f31ebd11261de83bb1e9e0f7421584491e46088c7b6821f1e0a01140fb801d0056113447787331d5a091c061444d877a0f741dd8f4f085611247918f3b043e3c143ac8fe10eae201c2a380451ee617fc302815902b63dc47b78ee71daa095486d82bf01ca0f140804449877a3cec224842b077a3c140e881f704520ef41dd8f4f0a8e01147b985fb0c023dc47b7827704aa2bec0444449877a0eec7a7842b07ba08947b685670a723cec0fb81591dce2004871442b87ba009400e809a88233c2c12a8f8287bb0eec1de83dd0822181c02f4411a08a0fe420183ff1ea10f76215860707ba1042215c3bb077a017a1eec3bd07760f741f883f71d0d0f8631c83e088230ef41dd886a87c30eec1e093c285a70b4c4ad849512a50f7674183fd1d190f3624b88a0863f13cc1c28748840f01c413b8e3e8397081c976417786d6328208fc11f110905360a68d7e823f047c43d817709c6072c3f0850f0a1a125c278888d10fe491444c41cb8776072a17fc19903361db208fc177110a126428787e1272a218c7d388e90b6221d49d1811f10b9080e1b1871e83c70e041d541cb8e7e3e9c7ca92ec82ef24b427183bd02ee143c28681cb09da) (ReplayFast.packedGroup 6 0xcdc30e82db000e100c1fd8d811c1600dc09991a5014e1d4c85a879f21c6356a031c0650b16000c002822d000e0cdc25b86ab0d5a0d1426288d911ba2e0c5c28b8103620b6c068869f16c2195c04c835b038e1634310862308be01d45a581d70582018c6c08d7109ea13c42188ffd0939075e0018d7504aa41246e8406380061a9416082b91922329c6b8856700c610c43f981db0ff21b3c1c390c7109208dc3c941c781a2001c0018dd71996363c6da80370862440439241b180ca001c2c58003000a08b45c086ad170a1aac5c18061067e0d1430e8693061206c45b586f716fe2ddc26a8355252e20cc41f91b519fe2ba409f8b7c800b01840328005067e000c2c5822906920cdc2ff86050516098c4d7400580ca01841d286f702b2063c001858b0452001c25f833f0d5a0d142628307000a122c5bc8b9b15da4b0c5b84005897e1ab42628827000906c63568b85067e0d141838b6b097e131424581d716f906a635784b70d561314326864f0aae11820cbc6930c9e41f4230419582660fdc07941339b920b0471a40f39c320b046e240a7868a0cfc1848dc91b4e029c71b40eb999e000c6538caf067e0d146558309014f07ec150409d803a089c966406580ca181c0304099800602646ba8d8f0586349a04cd04305820b14697408d8af6088c95b408b8006364415f8d4680cb01840018337068a3734032808b271608a403b80eb02660b6400e80031b0a34f4020820b06920cdc1a284c502b202646ae80f31c4e0394017808d19da098412981a9175a1d647f0810109322ec2046c09d1c4e34f40018d85032a029c68a806722ca02346fa413382b60192075c065000636140998dcc811701940018d851b9a082c0758df50116065c0998b60832f065c03240eb800636146e6820b066e0d140d8861101d506c60018d8505820afc72391131a79022e04584831c1d022e03280031b0a37340cb808b02670afc099419780060cdc1a292b28117000c6c28dcd04161abc19f86ad068a03ac181808b216a160c18386890d26389c6fa84b7098a391c22f844b16c9022e6d58dcd067e0d147258309054101960018d851b9a082c19b8345197e08c401b806505b6391c16091a516c21d4c3cf808b01d60c0c2ad40eb8006361403a8b4504aa094c0d8408b997e000c6c28dcd041636ac03190af0bfe3912032c08b0006361465f82311b9a082c70783e500ca236c0cb81c71bea0f3c69e80eb1c96055441040eb803a000c6c280370d621abc2c285310aa203ac7204197800636146e6820b06920cfc6d587a91c961a4c0cb857d07a23912045c003046232fc19f834501160c0c0ec83088117000c1188cbf1b9a3f4c0ec8dab1c960bac00182311b0a37341058349067e07442ff8e450516022a0eccdab0006361401b8dcd04221abc19f86ad068a42d42c18d5d060e0ba43448693239a391a0e3c01d033e000c6c28dcd0d621abc19b86ab068a444c2ab82d91a7a14c432982bf0b0a111c72581c71c4d06c667691231c8106b60018d8104aa205c1f340d1800614ec29b8d8e8123138c12e408d896e13142cb407580060d2419b8261224615c2039c53f008a0954946406d8aae06f2030c0031b2e37840368cd3042201cc03a8e4d0a7602340488e23104e42d471e8d6d080601840688dbd0462387a048c003042a365a046c0751cca1a8403a8e4d00e601b466980031b2e0854711808d04623f4a046cde10006365c66982111b7a08b41f740759bc2000c6cb806d19a6084419b83451c7a01d4732808d1cc20b6c34e82c10c1a306c48387f101220fe46de8e071c4615340de408d803a01d4732806d19a6378471e80031b2e084401b86b10d5e152c04685310af215ec71181b11b79023603a8e6500da334c6f08e3d00e6000c6cb819f1b7a0bac3f8890d057e0ffc6a491131c0d01d600e80731bc2000c6cb86b10d5e0cdc1a28577011a167c34a80310a62398416d82c1120901ce0368cd3035a3934039819f00ea388c0de80031b2e378401b821105ca473473085571c0e10042a88e55106e05146b6806101d506b6039819f00ea388c0de8de10006365c0368cd3042200dc2a5854d1cc2381c8d2875b0f5635a471e4075803a01cc0cf806d1bc2000c6cb86b106921abc19b834500ea39342bd85310a9615342a493f91cc2076472a8263058209545d640758006365c036821519a501ce1728de10006365c0368cd304220cfc1a28dbd06120c1c85a8e23217e1d9c84e87a71c7901b66f080031b2e0d2425f833f068a1314105806d00e601dc03c80751a420a246de8e231ada0c1c13a82e90f5a3994248847517e1023635786ad258901b671e806d1b7a02340d683f1060a3784262808d106e12fc245819f037a000c6cb820b066e0d14111854b27f2055c34e877116cd0fc60368dbd011a0d2419f83f104463fb48a543f180da36f40d6808d1c7a0c1672683fd1c0e109446a8608835b023441b833f069212fc26281ad091628d433b8fed1fc506b60cf808d037a14cc0018d971bc2082c85a81ad0446152c34e8b80835b378473280031b2e082c72691030ff21d7481c81551a91023600e819f1c7a000c6cb8de104160cdc19f83b10d620d2435784bf0d5a1314711808d035a0fc424385851fe620b4182853104461a8c2a885571c9a39541318e0704aa36b45dd83131785))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7401f8b61183e30640d781e50082304c32f8d46807f0074032853b000a001c35786b1033e00e400085570a62444c2c2803d007e011423683e2808b371415f8d34807f022c6ed4001803a019429d8005007a00e4003819f03a2162c00186b10d5e0cdc25f86ad068a131416d80010aa614c42af85850b26121c34f87f718ea2e0463c8c1b207e13d40f280f3220e30e4236838705f100060018345066e0b6c032853b000a00f4003858b007e37447098e530aca420c16087f90fee306c3ae903f0d3e06bc88380011ac20fa42358a7a807f019429d803d000e00fc07980990aca420c3fb87ff207e4274883804502aa3552022c2c10f4e359c0ab8cca807f000c1a2833705b6001c12a8571175900f601c800700ca000c26484bf096e13146c08dc90a76084c0228e0b21061fe43ae90391a72444c71a8133234a06ac01e8ce3224600fa022c065000636046e48c930072001c002819f0b160cdc35286ab0d5a0d140de88370aa6155c71582db1c6a04cc60f8c1d18361adc34f86770cae42d47f18c131ab633cc6e7838705ce2c545d6824f1a1900e60038005033e019400180391b0237246f8821300c606f489980031b0201146e482130a761d743f281af00c204ca031c0031b023724109853b0d5e1aac7058dad21060ad409987f90f4a1d7404787e5088e194c030c551007f09547154039800e001403280610072018c29d803f1b8237a4109856521061fe43fb87ff0eba40fc84e9039220e1e9c6988d5702ae32ca01fc06b1b8a083c2b2853b10da420c1358caf0fee34bc0ab903f007d01ae29d86af097e1ab426282131fb601ac036886d1c3201bc022853b0d5e1aac3d2875d011e1f940d78447056a194c2a882551c2501b629d86af097e1aac2628cb7199636b484182b50ff21e943ae808f1aee1f9422386530c9e15443498cc3090e333c2dd846d18ed01ae109806b00d901be3fc91031c3a1a4c416406da2ee01ba035c21322ee3f6c29d86af096e1aac2628dad21060ad43fc87a5011e111c0ad8d45032e194c2a8807480c7000c26484bf096e13146bc90a90aca000c6ba821910da09ac653815b1a4d00e60038005033e019400181bd106e14cc23580631af23f5c69380031aea08646bc819f037a16543fc87f70f4a2034035803902b6329a035c0031af214cc1e985fd0aa2362421284271b1a34042b08d4e80c7001c032806100c637042ff8dd50ac218140398dd080c7007400288370b0e001c0cf80650b16000c35884bf067e1aac35684c50426018c1188fd30eea2e0c5c28b8124de19dc574869f1a6e38449ab883316c235bc5bd406380ca084c002819f037a14cc003806b00c60114036880b035d01b60328213000e00140cf81bd00d6018c8bb883700c20ad4036815b1a8901b602282130a661aac036864f088e44d41e9406d8d2601b203acd411a8e158c039406d898a12fc40d406380060d2419b8dff0aa206a412a826317aa18fc5d682bf00c501ae0018337096e0d14262861d05823f6c16d845f182e113c031c15b1a61001e002819f00ca162c0308003000e187403183e7037a18142ae406380c201940028063000e18740018345066e0b6c29b819f0b160cfc35586ad00d63604109813300da06f42a98e2b00ea09545d98bb5176e1a7c35a92e10cae2eac5d883a7214101b67058565175e382c2c5834b000636040d681aa80d7018c003861d000614dc20183f700d635f40ca8cb70426235470985ff1c2e158422e87f90eba3a4a035c063000e067c2c581bd0aa601ac03688370b0e000c1a283370c3a0b6c1a4833f084a3634160807506063fb485382551a862eca036c4251ca101ae0cf81bd0aa620dc2c38063000e18740018345066e0b6c2c58349067e01ac6c482c1084e0c0c7f68d19214e09e46a18be880d715842018063000616940358ca7084e084c64d845d0fee20348a2406b8112018e2c5800306920cfc1a28dc91aea10cc07583fd0b0e20dc6e08075084a109c1818fed106209546ea8d07214e09e46a18ba6800f067c0038dc90866375c1fe81bd0aae3702003c063000e067c03683f707fa01ac05380d1035206f45ad83e68353155c2a88df881a30c3c6ff406b87fa0fdc0cf80d1037a01ac2ab841281a3007435886af07ce386470b855720a5029e03683f70006158405383e71c3235f488982131a6a11748019038814f018c003808980060d2441b85870ac2162c19f83031fda07dc853845d0ffa1e2c0ad8003068a0cdc16c82e503ee0cfc04483a525c20c6c0d4809881130cfc1a28d430d1d01b60cf80031b0238d429d806d07ce37c40de8425008a109c2a88e311a2238ac2b085a5228a203c3ae808880db00740018d81042614ec0cf86b10d5e155c88985311a72157c5d7903880c7067c20183fb080238d4705806d1be1001e0cf8cbb19960fdc1fe8cb700da32ca002c0650b1601840018349066e0d140038005045a018c06880eb014e071c6538cbb19960ff465985572226181486f82d9193e330c64b82690361071e001834909920cdc25f84b7068a131420184011b0238d46f885572226181486f82d91a7238ac1348ce303630afc12c8b4481d737242018cae81a332ac2018da6814f000c1a283370c3a0b6c2c5822d000e0cfc0538ca719760b041fb80eb196e42d41838ca305d22d7a053c003068a) (ReplayFast.packedGroup 6 0x1a9c05f838f10ce210c0b080bf06f20a949db885a84ab081c44086a7017e0e441c7839507260de40cf88a5115a233c45788ab06be13c4152823504aa20cc91088b684ab20fc39d86d504ee36e2103c3ad017d048e152816106ae1aa411a873b0e7a4d8442540bf800202fa060c1a3033a0b6408c8522817f095405f80c111ee168c10340c1833e067406040bf817e048a103c01b0046026a05fc3af06ce081c05f819d04ae15d205fc01b005202fa12ac2070246216c1138367003600a442a8257017e067c0ce82550b2207fc74f41238342068c091834c840f00d47e2836307e20ebc43083f7033a216c0ac81a7040e219c18a8efa87ef0fc40ce819f03f2068473685f5051604321f8c85507d22222091c01b004600a40b180bf02450fbe1b2801b0342067401492d8840f067c0d1820687d3168c9c543e7828a11a21f2c6391f550d0e464839d12050bde27e93a8859f067c0d0938b0bea0a2a165c66d0cce01945b4429d86260bda13fc5bf04fe1b8425884bd1fba0ccc2d7427f865e0cec7ee84b50b5d06fe068870a813319fc173407f86260b2a03ec64722f9013e0ee900c805709b41d2824700562b64000839122e208ec1b18343269a031c1d8804f05ba0b640d985fb01324bec03f819d0f462cdc14e827f26360b3c2f98b370b9e058c2608343098e05941b1807d037e2bc45ba8b991c5a1d2c5cd8d090de62e72167c4c1098e121a0dfcb370982131c0b281bf15ca197c2438aea853b09fc01a8ccd1c92386c6ec83fb0aca1fd43fd829c837f173c26084c723c24d9c0928491059e227c0df8b72859f2e5c0dfc63300e901f65448a6514fa4784961812509222a0a015c001072208ec1b18fc51f6a00ac0df807d00560e44000823b06c645c41d885f7018e4aec019408f851e023c14441bf9f3a0704028801c80fb00ac058839104760d8c83180011f8a45c41d886f51bca01d47f480c7017a4c7c2148a5b131618742d892da805700047db83911f6a08ec1b18fbd04c206fc01581db01b24c72015c363047609841c8800122fe15548318fc500ea3fa403e802a809f08ec00083630722013c87b8ad9069901fe03f80850511013e1c8823b009e3e741b18001059e0d340b481730a41013e00085b1006a3edc1c881730476013c28e90a305120f9400f81f287cb013c2a4815b1be5013e1c880010b6200d47da83631f8a013c00e43e380061ac435782292716078401c43d3851e4ccc09940c1845207e4469401f803e005406043d190de05fa1e7c04d20024a221c3c21f256d0d2e20c84ad08a9040e274810302f10d1613586de866f13bc129431b8cfe19e401c430f89ae33ba182c4f1060713443888d6e858b19bc31582c505cd0be624984390a12445422b42f3847602ec06c9230804b00942ea429f86a60a7c39842eb8e7e3e9c7d942e789fa1b6a16dc4dd01fe1042162c5ef0bd200e215fc5770c2e00e2153c6c7096212e436f8fc5014d0a861b993b316923f742e1803884d715f47ee85a90079022e04585a90c621732134c5a90afe00e2074c0e905ce0a9c39a813084b302e45b48331065e407c36e85dd00c9094e268850a849f4bb447f8c72846f0d14355833700060b64329422d8c1e1a4c34642158d1a44ec343405380a63adc1ef85570d95007600e8c9c84230074429420f803a465a0edc01d239d076600e915e8213007408441d7803a4d5a0a3c01d028d071e00e91b0837b007417941b1803a38420d7c01d203906b600e8e0c835700746fb41a9803a4b520cbc01d2609065600e910882af00748794133803a432208bc01d2125042e00e90ce81e7007447d40eb803a4a3a068c01d1fe9031e00e8a84814f00745184099803a031a047c01d0fcd022e00e889c8113007490c4075803a372a039c01d1c0501be00e926880db007408b406b803a49b2032c01d24c5018e00e926080c300740854045803a4182020c01d20a500fe00e9028807b00743644039803a14c2017c01d005d00de27e866f0db5001e29d90072071001626a84f10bf100060008039000a01942c581f7118e01dc8b54001807200140cf8001037a155c003806500060d1419b82db0b1600dc34f8c1b0132131441b84bf02aa122a01bc065007200140cf8001037a155c0018345066e0b6c2a98837007a001c25f86ab0d5a131485a8037183a306c60f86771fc633cc6e78b15175a34dc4199221182900de85a8837033e06f42ab803f0b2a1ffc84e80371ace0b046aa4037813200dc02082c102b6332a020c09902b632ba01bc03721a900fe04c8003068a0cdc16d846b0b161aac6c7803f093e1f548db403f888e32b42c64001803a00f401c8007000a067c032858b00061ac426486af097e12dc26280012152159401f8041056a01142c285310fba14cc04c90830fee40fc88387eb1a9a055c6534045898a132400184bf096e42a401f86af0d56121c63a869f0aae194c2239139093d0106002803d000213142648003097e12dc854803f00ca00e4003858b066e0d140208657090e31d460c85bd0d3d010600e8005007a000426284c9000612fc25b90a9007e0194003819f0d621abc6c885850a6214cc1f1403f800611ac236846f1b2229ec6a64001803a01940028039000e067c00186b10d5e0cdc25f86ad068a131429d80010aae444c29882d90abe16142c984870ff2)) (q (ReplayFast.packedGroup 6 0x48f204ac1fb01290f6e28684f109e62cfa1a3c4d30e4d0bc679682f11dd9075619c8fc680d309d403481d4811f15442d580388037006c047422f803608ba103c01b040d082e00d820a85ef006c17b41bf803606fa134c01b04d10c6e00d831a84d7006c13542a180360a82162c01b0589007600d801c8423006c108420f8036083a0ecc01b03b1042600d810883af006c0eb41478036051a0e3c01b038d06f600d81bc8527006c14941b1803606c20d7c01b035d06b600d81ac8357006c0d541a9803606a20cbc01b032d065600d819482af006c0ab4133803604ca079c01b01e503ae00d80ea81a3006c06840bf8036104a053c01b014d022600d808880eb006c03a4073803601ca037c01b00dd01b600d806c80d7006c035406580360192031c01b00c500fe00d803e807b006c01e4039803600e2017c02f0037006c1a380bf10d1006e1f8829b00350d261d48ca8868f091c00d433d867a130437041fd87b63c6477d81fd1d010afe0929318833f3e8c41f9341240e3432047c1d708e9018604785e707c613ec0cf806108760a3415f8fd308da47c215fc677072e42ac14782bf06660d1c1a483e887c710ec27d833f87d6010a030c0df01b2067c04791c30bce13ec210867707c60cfc03081930dee336a210c0df01b2067c04791c30bce10ec27d90ab090e4d9423687af067e0184237833f213e0d0419983e984864dac08b81d70b3e1a7a19fc33f0692427a030c43b09f6058c273847500c243442178461081a121c02187dc87c710ec7e980432101067e8e185e7033e4ccc146833d067e0e4421d84fb084213342738192811f179c2d1938b07d219cc8e1808f0bda18240eb86f72316064a047c5a307d2179c334938b08b2181421f83e30d4616c401a8673238613ec21a808f09ce3caa047c5510216023c237c391032510d621d84fb090a055421a92d108c210343ee8aba88b3168c1f48677238610ec27d846f26ea1a8c21f85b107c6109c2108035099a11648f884cf024a056402f8a0d14660c7c4cf446f81be03642d1938b07d21a4c237847589ce01847d5446f8dee47da1f4c5a307d217b430286a087d30fa421d84fb090e0fac2d181d70d3d11b67e98502845f036c06a802f028e492a114c5a3045e012c114446981ca019c37d445f80ce027c381445d855e48e2003c213000d113e33582b1061510fe2cf9362885b1a7401886a2852b0dd414a42cb870213c49cb42598de241b2056c2cb16da096405684f31ff22e3c1bf84f31f4620fc0c0923304f247645ac42eb8cee4d92165c259171e02b49618b890596462c53f842d05d62e32216c43b09ca0f9465a80f516c60c4c14f42eb84b22e3c9618b89015a0b2c8c58a7f06a60bac21688f285d710ec3cb87991a6e12c417542cb8c3a190431c8b63171a0d3c8da929684b323841bf84f304b22e341aa82f716da0b2c1e8842d86260f3c5b142f78dd6466c33885d70bba075c34e42cb824a04b417b8b8884b3238437282cb0c72096217ac34f05e90bee25e842c846f1abc11b40938b0a024a15fc33905f509fe373827e8347068c15f43e589ca0f92085c33b02150b1e1ae82c6832f02f40cb44138d5648921f7c38309550a4e2c2829285eb0c4c17a43d986da4d120d8c39703610e9e08a8856868b40241ec4211835608421a1c3391c9d0b3e1b991de82170d2408540f38dd603ca105c4fd06361b7a103c369072a1ba41a2871c83431b9405c40ad89a6079c26b8a7f015a2e2c0cec63924a1048e8ec879681830e5437682908047126c285401b90b6008c00d402d84ee3b1413a8f308037006c434885f05320fc2014c6ab2761006e00d886910b6008e0c883ee8037216c00d819d03424d44130832f0245006e105819f033a0dc400d8355069e10c4472890b2326030200dc19d06e210fc2d8820b0862081c0118123072e00a401682cf07d2239446b91b500350b3e0608412805b239c1f4896c8053067c47983f90f3225244b88fa70051008e10385b10342008c1678381005a0eac25187991f4e4ef47f788c8859f0634467402d84da067c0d0838107561e5c3cc883f1f4e1b542e7828b073a0d0c45b802989be4ef2011c2070b6209b41d38029005a008c4218fa7003623941a182ce805b081c01484f1118206847f7402991ce233c1ce82ce8047067c0d086d50b9e0a2c1ce88a32716168c461401b8036008c0168029277a135426f893e841706840ce8431040e224444a835504163fbc427420b833e067422783f9065e07fc105843f03f2180477a43f987f223ca227c19f03420a2c14485cf0ae5112e68788fc886704b4249847a88630dcc981442d898610b424344258dce4672209c9130626241a208c49324a5100e599879c87ff125c67343fd874219bc09f902d25be40ca16dc43905b50fe63cb8fa3107e0e4a1fbc313077b0d547dc86ba875f3ec41d5439391fa4ce4919436789aa142a113c4f10da9081e1cf8123833e0684694410d89d20ef205fc1a3033a02fc197812305b2081c05f8391021a2152103c15b044d048e103812284ab20fc39d82730da9048e05f8393109e02fc1ca88951112095405f838f0322218443380bf06f2224442d8bcb024621e212ac0bf0722217a103c0bf072a225405f839110be095410380bf07220e4c0cf836724664eac13bc27904ee3ad21b3c25510c2) (ReplayFast.packedGroup 6 0x135c0af89730d4e081a004c009012a10ec272829105f613f4192927306521b1c318826905ce026405f426984d609a4243432989fa0cbc19a86e124d6082a192c4fd0876139435586c31fba190c1978335041616b437042fb852213644b784d9012a111c00486b308890a4626c86e70de225ba04ac09502f6023c0b5872109b2148448e86e905210256441808f09ae025471d8522812b220c279808f09ae057c1038009110602544aa8499125d0a4626c896e812b136444182fb076a38841d98e0508d6136428c800d0a2e0a44337902b073e398c7f186611b7646bc4158d950ed202546ef4011910613cc04784d702be081a004c00908fa0044441895d09b225bc279808f09ae057c1dc83b7084a12bc192832906720e541cd891d122a0cf41898d0512111096008895d09b225bc3a88e2d122a0e6c192c4d9084a25ba008c17b1796023c0b581928013220c26c808f09ae148c2608009088e023c44184d70a4613cc28587df0f961acc26c85190772145c28a83b5093e11dc3318823103a189444586391c650026047888309ae148c19284f30a161f8439f816f0f861f7c3e586b309b214641dc8517076a140c24f84770cc6208c397881d00124d844ac89550a822442004c08f1106135c28c83b3002200241dc85150202189c229450389b213064b084c112b914062cc806489b3220c278808f09ae0ee41db9267170d132630e8ca0898b0ac467a44aba5d232c431d80650ce61a72153c6ab1a6632c41b7863b096612c42e285bf054e029c19c861b0db61774032447d910611f44a68497124911f64418493093224a2222c95912e64dec12c85c50b7e105e33986690071051e120814687e310ec36843df8c3a482219ec353025a13dc1e840bf8d5a1b8419e832f017e13342d58fdc864f175c13f43238b961b2a047c883109a11f426c832308fa023c27886a9031a0c9c0b08206811f11f4191808f05f7256424c8936811f0c8c20b847d011e1312162c6e5006e15fc03542078a1a0fc43f0410386ea0434081810f005d030e0aa810c811f023c1ef818d118a13a42808207123a0dfc27983750d56058c28180530186130c17d90d30bc60b1217dc3b307720ed41db8de31bce1de43a58181019602ac17d852d09550bee36c826a8187023c1ef86ab02c6140427484cd01860bec162c6e70db5030e04783df0d56058c28084e9099a10341ba867f018503b61f680a881871b9c01e408f8a0213a435581630dca34fc9278c05054218ac31b808f058a13342228027003203b4061810c898b25cc4ab84930a6225aa23ec417098a13240ce89730a6e491417b86eb12be245c0c683b9076a232c716812d0e9a1c4c90a847c8993131420b8323033a1324289895f0a7f125c49945138876104c00d9255015113161918417098a257424b892e898b364c8c58557022625ac86f810c883322fc24b88b2882f063442884f30d4e13540b083b707721dec3ef83e589e6135428643df92ba124c4aa4327917a126445943238832213420b888307be0f9426a84f10d520ecc1dc83b70a464544285832706461f848508fa70cae1aec30e818d231623146f590170d3d0f9635483e5031a22fa1f2c4d50a450f7e44184170d52213420c818d07be13141f281130a25131645f852309a624f21f2c6a907ca232c29184d3128d0f9629f83e5098914fe3548513917a136429144c58d52231429184d312890f7e27886a909a20f7c45f88cb118a12d6378806b0ce64baa20bc84d082e1314289896b12de1b9c92785bf0b8a12d229dc5dd013114de27984c88a670e7c24745138832105c4ae44c592c613140c688c4882f106428984168a6349144af4513a48a21f220bc419109a105c28989728a470ee41db816109e64542289c969098a063446844178de2105c4a58417127a34fc289924e8a431bcc37289208a271544162441787660ee41db8d73033a494403586f10b62136430e851308a61f1c3e084168a2725344ac84db8bba00da262c4f30989132e1d0902c89831b9471d4419909a220c2658419031a22e40b084c10a0606744a244c189de0ee41da850b0fbe1f2c26084771296195c3739088883313bc26584d30832044c02983b307720edc2848def1bd6453a20cc4d307660edc20c810c8997224c289888309de136c265451389aa137c4a044d98a06254426c89408a071344269893a89b71a9c1ef44cb831a2142264c18d119513160b083b707721a9c26a87790fc20d9a1efc3b9076e05848a8405787720edc28580570fbe0c94191877a80af0ee41db8023064e0ca48a8405386ea13a4029810d00ae444c1ef8553052910660588513083113061dc83b70d5213d43bd445588321d8c22a44bf831e234225cc2a90f3511c62388d0c896b0c6c84444ad8552250a255c16107720edc257875102fd128e1aa88f2893f0ee41da812d08f21f3c3a88e2c893b13fc8f8449b8a024a52242c1b70b4208c2241c2a9263601cc8cf44758c6a00e2200c133031508167a38e97040a3cba1fdc23b06620abc1318fc300a200ba1fac3fb1eca0fd47bd43fb88020fec7ab446f8d7a137c26d8c7e88973e8c41f844a88b308ec03a91db26a510d62e486e7249d10860d992ac80370f8c27381630035104e1f184fb09ce058c21d848700370fb400090d1081a103c00d43f1876e0ee43bc43e9872e))) (q (q (ReplayFast.packedGroup 6 0x462a2b1c1790a3302ec28c456186e2058c11d839708be172421882950ab219422adc5c91f85155e6ce82f30a32040a2a9c2af005105ee27d817b0152130c4a787df07b5153604482110b3e2d72251c83f1a1a3e8c2888f8b277a128c306853d19ee003a2a5c5c90529152626884d3164d15063118b268a7f0c4c31183bc8a6f074c9aa4531827200ba296ca631ade2822162c66f058a1232291c9e1053226ca290c3131369146e1b887728a131e848fa82de88b3034456440b986e602e2159c6f106e617242248b490c56116213fc5e3233a4224602827f065e199c0538065056513b65a480a68837134c24c83c50a1213b420d4519817a00ba28bc195051d046e27481110c76319c08d810c8a2b04c439b80128a27172c2e180388a0734b42f2839f0b461bac72b86dd0cce022226cc5a32721081e2d186a1040e1a8c8289389255913061aa920311e512fe2d187b4895f168c3758c052112178c33380890c11127e1ac8170890f134c28644838dda0ec220cc13d19ba19c492043cd879a106223ec4d50a1a1f3491040f18e7e03c223cc36b02ca0aa409e839921c246ec0ec8482843b087499e44778b461a6a234c629103e0fe222fc6af2025114e0d98f9c8013002423444458012117a127c009049d03de00480f680270024009400f8012003a212c0090f1d106600487ba87f7002428d43f980121e421e6c0090e110ee600486fe876f0d9400842fd84760e740b286ad0a0a339487f85e51f9e0d347e6861705fa1a3210ad06304290ed637b8544876700241af838d09aa14346df87df0fc220fc7d38d0d0a521af430685690a7a16d43f6433d9f921f82194c2a91a110b268ec87de854f0e7409e844f03d60c2c148c08907f509be27483cc84d71d2c3a6876d0f0a09ba103c5a308421a8205fc207017e269494e8a52840f081c52b84f114a1081e5288207017e06344d24207840e0a44153420784d6275c52a80bf134a4a9c4f682070652288a135c26b14a90af603a828e854f0a9c52a82c90856139452385c9094a262428687e10e7e4d845008cb114a50a9e05f89a5057a0a9a194c37d13120d84252850d0fc21fa414c91850e2e26fc1d581b32406280215ec989059212941038a230a1a0af43f087e913da1cfc7d387171f924bb47d7873106d60b0c50042bd870226241b086a702be1294043850d053209cc3ef87e1137e1cec39f8fa7230a06cc9768faf057a2802164c9d7094a26242b68a3c854f32a452b426b9312053451e4207817e063c4d240bf84d602fc10384350651081e5288a55040e0a9c05f4207817e081c164433581123f0a103c4d5040e288c88d8329040e02fc8ce839b1426422432b8339144609ac1b8829904ea26fc17a877314010ca605f817b05f74c240c942c99fca27b2135c0bf04d60a9e3758a5284d709ac4f68fe5017d09ae1038a23052e275a103d309017d07461c686a902c23e8c41f93210e7502fe52b80bf13da112c39e81d113ae0a5c5118a3d1afe0a9a0e8c1d1140202fc4f68a5708961cf41038a2314a60b2452a8373089a1bc405c826a859302fc4f68299137e295c225879703a2280452985a3071a0d3c1d5883309f21aa40b08a511f16187415c869f0cae485c66a884304e21db2103c1d1140202fc4f68a5708961cf41038a550b921bd41e6924f09ca09ae4c49361148d081e05f89ed14ae112c419873d054e0d9463988e9016216c452982670dee37ea0e8c0bf13da295c225873d040e275c14b8a2304d6295451e8d7f03a22622135c12f054d081e135820714a90a9e0c88988840f02fc4f68a57089620cc1038989147a137c0c88a2305324ef494b9195137d081e1b580bf13da295c22588330e7a31cc97688e91f5e02c407a85b10c3a099c1a082dc817f295c05f82a714020b244eb8357040e0644511829b137e4ddc509831307f207840358a528593081c2268a52854f081c0e8d27114a502fe52b8a55017e275c10381911446294c14d89bf054e28041af838d0d5205842d1937714260c4c15288f307f21e5c3cc81d10e761df417a8cd905910a9e103819114460a6c4df819114460d7c25c8a13236a488451e40bf94aa295c1538a0106b6081c1b8823b147a137c05f8a2305f6284c8da8d6f0d761af4523861d0b62044c192d00b04c50bee11d838d072e4e6c7fd89bf0f2e0c641d540bf817e2942153c2a714a50b9e11d83971f6e3e84831854f03d60222153c02b14460d54103823b254a0dc40b180eb142646d40888a51234613547c586bd0c3a16c46c3801d1f850a463788a52840f081c0bd819284d7492452942079312081c52a839114a609a61b4938484670da497b420787220d849b389d7025e08cc8ec8a12825f138c39e88330ad623a205fc4d5072213e411d8706812b080c0c9408f8e96210c68693410cae049439540578dea163a008c6f722a5002644584d90012225a006c6e5054d002694e80091106003420c8009118a0024008400d80122314004800d117e004626c924511a100360478009002222c426c888309ae146400683b90a2e0ed42778ce700ae1f7c3f087cb0e7e11e423b8f9705da04bc39c88290cc50046984800909b212fa004c08f1106135c00885230d4e002444940118012004435380bf12d600244af9245012902fe00886a7001214fc44140958012220c27984d9011e) (ReplayFast.packedGroup 6 0x48247e9930d091910861b58e4285e310c400d8193094a0004717834902a209141788657023e2982178c01b0002064c0a8813f091a3e447f182f1142d09161a4813f09fe0dac30385ff00661be40ad82450a121084955920b01561222181c01b0606064a122c5c9027e42342d5848d088209141f58645042110c6000801b032604fc9748701029e153220fc6010b321682170c15108760dac08c813f211a12742c1868926fe0ab480582e0881f0f8c10842d78232013409f91a30eee05720a8ccdf03b20dac154839902a248e416b81a886070e84247800085972b2c24c8ad283eb0dcc1ce84310ab609948164185984a322c9b08ae0806348d42d193868003006c0c980010062289a000c1650002061427d81f509ca04fc79541f586060614953803109f6006c37c813f23e20fac1f6842703ea27c413b8a5f131a28141658a608607132c0c284270b25061600d8185032509960289064830b06140189379003638bc5668a61060633ba0e1ca4b26c226320c2c01b0326061400d8acd006232a429f82e50fc21c9a0c2c01b0326006c27580310d1e1be426585e3206619fc33c821100f2193c09f8165030a070c303826480c317245b4403180620f8c21d80610036064c84684018cd210fc1084031803600c40c9433f89f610ac5a48449096618ac19f82108063018401882f58b922d24224862b042206ac2cc86088063006c09f814f248a0a84290859f0062103a030c01b00c2064a105c3f11ff102a63f087e90e2e1302030c0a9087649bc1f18061248a13ec00d813f08c642348f886570cd23f8c10893af041627e451589e5141626dc2788401054a0c548f7420b8d72082c17a84f1242e212438b83ab0e622e4217aca0913ea286c4e381d305e902a600d819308c604fc00086f1003613ac30285ff083e053c0b284fb2772123405482110d2602ac0c281c304cb09948de855c883f04fc0a7816509f6107c21384cd21a640b4220869f065e0cec108855904c5148615082e50a4227e451085671451148627882a115aa158428587e10e7e1ed4290456189321ed452642e585ca293a231c13f029e1a5c2cf840fa11a1104108403f89ca1034207803f00da118a2a5d1490a2514fe39f8fa70b5214864c78a4d26c2281a251c983145e4d844fd43038fc21cfc1818a4a864726049b089f8860726349b08a0485cb2644504939514c50a864c18a2f13f608669ca8a3683830dcc31b8322813325d44cc89a3272a26aa00dc56500361a0c0e0801b031a10d42f18e2f0132496c10c84f30a161f847d385a914bd043e1b8802f0a32043c0bc4219933a14fc4d5420b841614844d9420b86320c5c4fb41c1a48a006a09cc4f3169d030e0a181390a32030a04cc48f07520cec84480990cf2022410881c11f3901e61d085c10b8e0c6c10585f72065006e00d844d14c2006c03c811d087613a435581630a964344206840f007e0fac29880a880f3006c226807880df13a4339806f054101e6717883d00f2006c67787df031a08641728a170ac227c422589a885cb33bc172856d140a0d3c1a2421980f220f408f86570afa006a03cc01b089a289a00dc079003628e42b28a0914c6293c24c818d02da0c0a00dc0790946006c0c6856509e24f9c10c8a4d1356281c51b834f204e1f7c1a2844b143212168ec89f2843300041b88163043219dc0a2843d07ce49742d5928b010a161c2668d9d088214640bc810f02b60114017923101b248d42428210843314fc10c85ad06aa11be278850d068b0e043ef91b30fd108661aa838109e233bc01185bd14220c144fb401b89e201e49f38a2913f20d6c28687e11f4e165c35d843b0c3a43e403c84f127ce14343f08fa70b2e006c251407989464f9c98b80791456298c5228a4f14720d541e284990a1e1f843f187e91f4e1ee438b846f252e16c430e8c99138e06344d688f3042e086203cc4a300f20aa40b180eb0b6901e62519317068a06342788079149a290c4d58a3714320f1424c90271e6a16f667b87de80f3128c98b8079068a4ba43da85990a9916d628d92348b5b284424c8a0c8ac7267c24c89a280f30634251931727ce28844ce8a1d071a126492990a1024a195c088848d0b56057403c85628a7f268c4cd853f1331165e5108a291ade27e2251c56527ce11ac717818d02da165c28587df0fc21fa47d18fa70e2e26a4530934100ce20fc9198a270946297a2b1c371022208ac2b145ab896646022d4ca051ade292a2d0c5af0071165e0b6850b0fbe3e8c4d493df11fa28aa2c9c1830939164652f8a05060a292a2c7c7471add087610e8204892344b49ed844109210d166d28344885f1a4c16e4413870210061c58754830b055c221842f0151053e1f58673091901be33486930b1d006e08e841300de006a0a4c5c7037a122c22080890ca6166434c40ef873a1002037c37102c605240a78185030601bc077804501764b1a1fac4990a1d0fce1fa83f280930124086458f8a260a522c6c0ab0151162e21d84e7105e229a202cfa3107e4d0468681250cae162c2464219843210122c5cfd3072515fe0a291828afb08ac088810d017602f4298802f0af30fb424643e59ade20ec3ca83e48aeb19dc0a292408ae7134c2688c7a8ae30d3c9d0456d9632182c58e401b8876006c0544531828614c22b3c499060915966c9811d2402)) (q (ReplayFast.packedGroup 6 0x11b42c641518dca0542082c105022a00ba0cdc6e5180a01aa0a8d22d0ce2195425d84b10be217ac13b80390c6e4f34361401f86de0ce419d82dd0d82007a080c151020106660cc819b0e75004e38280128aa30f14755454da5ae4882207c5990112103a2a2c6eb2459150e11a825a88b3116471642e786d60b9a29fc12d19d5069e0d38ea08a6f197c14e452d84f21b5a290c36525ed0f261e4874a877f0d441df450980d2210a270c4e124f1086e00b821a89db08ec1cb8552892b125423d44c181ca093a041c381271a48cc260874b010510ae0dd92ac837f13549de41498dce0c9c0da851d037d034633d80d100ca05220dfc5dd037d08be354838b104a1e4c32c865d045d0cde120802e838b0c9c215844916920cdc25884ec80b3195402c81c505a511de1b7863b19620aa42e285bf217a01cc23b450383c24bba22cc74f108e4bc21e4c73f1f4e0f22063c3270dce11642e28fdc80a3014406344ed8c561b6c2ee803889b71bac2f2850323364722266ce2d1771131e4c38d7f13a913161cd848e898709041e644ab8c3a3e2a248c9f324e227c21fcc34106660b72117c70507f108a637887d8828f0774114822f1982051c9b94463939e35fc4c0445d8fbe1f8441f8fa719fe273420bd22114311056910898e87e7211461843eb99fe29aa1e9c5c50b7e01ca184c6a106160c242d185992261075e1f181d687a3178499343cd872e41521e5c83324410c0e37383028577134c7fc425b86be16ec3538d7f016e1cf43a192db0e761dbc15d41a58e864b6c3b7861d04b6069469243c986c233ac63980f501620b7435f8266875f08c480083f2838b160489841218c9204840e243ad8dea0da431d8cb12492151419c90bc857f20fc7d184fb129e4d0468684c3057d0cfe5a6897a815f0114057424789de091a19bc6e509d90c6e1b5921285f31bc425542e189260cda167c3730ab50ace92482b284ff1b9c13f42b1800202fa150c6eb09b509de33584c4809f0e5c027426586a60eba123c4d105f109161bf83d0843b0d8420a421b873a0f4a045c5510115085e1b985c90d95082e1be838106fe2c4a103c00113a507e626a81f883ff112c3ef41cf8dce0c9c0e741f986aa008a0e7c36f036a018c25986c50b8a019418d90c0836b0dbc03186c682f70f2c1e483cc82db30cc9108bb882a33f84009414986de19143624109a5d218fc01c405582120432024c1cf00aa01440864047808e0122078c30102e1007e85c8062800300041b2801f07220ec4000801f0bce3fa40c8826481df105c4d1409b843e057201ac035192a2b6200fc001031e4c240b6809b003e06442528a611ff20fc44d4409b80020d940c786f7003e06441d8833b06724da41db83e30136091422080c102da129407782770416265a077c9f51412286c29b89c68137168c07790a70bb2087204cc7e100d33e9c078401f80020d940bd801f07620de419d845d031e454c1f5806914c238bc4d486e32142494c68d85cf0cae04940658099138644640f783ed04024aec04d409980020d940bd801f07620cec263860308a501a600f817b05c1007e22e8001031e0d940bd8069067e0ec419d939f06ca454c1378a610b920ac40b683eb274a0b3c19d8e2f036a099c2859065003e1f847f8873f04ee128c4f589e102a225ea034c45d0002063c0b683eb00d2292c717850b0fc23e9c2c8852c80d300041b2817b07620de48a9820703de06441f5818f074a091c04c81491e8a3cb49298d1b03fe01a20a4c00102f60d948a9820703de00041b283b10676064427d82a1085a12649a989bd042e05220bdc607099a056c0ac800106ca118c26383ad0dea1bdc27d817b27f60aa43ba849082f7000437b86f524b6063c22e84cd02b20d9423184c71386298410d81f913524aac0bd44cd8066118a263cdf3036646440ad82d90552086a231c00103221bd437b845d05ca38bc2c8445da61200021f5c1910949085e0ac8201842e3c641008e80842f085c1f54441a46a07ba078d1f901e110c63589330882f26649b08974843701dc0ac8416841b086c1068f0e85633f7436284e50a4d09963028264847f07ac11f426584760d941324291856207ac14844298d56139486842e9a7b61caa13ac2e9063d01a613a82e90e4601a211fc685061905ce1a0823f061619f401c414b8a3205cc0a5845c84cb3f641328262881f4db41334245a5fa4f4c8fd421d8d42103c3514209898e0912102c205043a3a041048f1883e31d2c7d1873f1f4e1f7c0f844179fc641c42464277871609dc6df440f8ab2105a1f5c1ff1cf10f5683a807b80f615e2057c02f0a3202ba1d4c4d509a63022122c4410c3246ec01c415189ae12642a140ef8b4618240de86a080f3168c9d7400180f20004513401b86c20542000c01b05c20002021c4ff027e03ba00dc01b23ee010a0a8c84307aa211a021c0010752010c12f81190df2468c974840e8087000400d80430326054412240438e02010a03ec4e500f90c0e27e923a85c3469c97482e105e319cc10842e18d3a1a8431f82d78b3208420fac37b06fa278a021d2e906d613ec2a6814f0bbe0fac021813f028602ac30292c880f3006c0c9807900020b5c18182e080f3006c0c9813f000208ac27f8b9f06d610c4178823b1bca0e7407781f5205a418c08a842900ea192c03c8fcd0f02) (ReplayFast.packedGroup 6 0x2782026c73f0841003e4f881c5001e0d8c04c804d0dee49241db83b500020ac40c8833906760de40f6857d0a8a0ef41e480690b5a29a2034c069074d0f265898bf7155638b409683c8877b2c446088bf5181e302c32f853886cf0ca4047407185524da2026c04d132e13cc038831d174a303448083b2863b0d8c2c8936880e32724026899700e20d8c93b85a880e313cc0c88a8b1556226c1d9404d863a27cc026871b0b6201c427989c913d216d44f3404d83222aa437b845b05f211dc555804d154e2a841c6855915450c765888af31626116c38d8bcb09e229a42d88b0d161602dc20d8b088133003c02c89f080e327cc5e589ea80b31bb4038404d95522f2c552400f93e21244007804d13ca016404c836b063a278c154936913d50c7615892c313e9082e89287b481330ac418e849305c20aa42cb87e11f4e3e2c30e8d8712f5016602681c513e2124400789e504160d541b584d511522c4c2788059161a0464944864126d22aec8d181b319420d041568b05117636c41de81e3266e16c42d2853d0f2e173c2d7883f0072314c2af865b08d1016627883550562124c04c80050a5e29a42d88ca50a3501360e289f10922003c02c836700990e6e24992b086cf135415883cf06120c741178bee863b0ac41bf84d50926494c09689e2809b0164158804d079e1bac18e8bfc80b32c1c1aa83cf0dd600dc5868b0f05c21f843f48fa70e2e3e2c0df861d0b62326402c8b0511764d7204cc36b01310c76583831d06f2123a18ec4930b250136092812d05a62faa007c49113e2071428a800f009a4a246a5839b0b82168c3da89f483ef0dfc1aa84f302c21354353849305c207e492987df0fc20a6c09681291f4e0c747c581bf0f12187c1268764801f27c424881c5073614542e0837f06aa13cc26a89eb001e02fc24982e103f227d4002811f0dc60d144d7865d0b4a07dc2ea85bd0639003e2e089f5139211ac93b837f06aa13cc26a836727be494c002811f0dc61f841a280670b723e9c007861f1f15045608a815c8b8317045d045c389e61354002850b0fbe1f840e8873f04a231ca2e0c4f308fa2fea28ac1c521f50e6e1e7851486131bac154867107360c2228ad0fb13ca13543758037017e14542498497180514561bf9253024a04b416989e28543135c1bf84f30fbe1f847d1873f0a22060428a8f96806f0a845e780370bae04222dec80d0f0d145628a92788b6b02dc20d45ad95564b0c5504491838a12440c945a986be13cc0b084d50d4e142c3f0873f1f4e34240b886bd05460aa412889e3070a1db22d0c1c50325165e1b584f30133135404c850a8983019c260816e820300ec0804593a42a11ea2a2c4d709a22a92210c35d090202cc0b7803b084113f627e85448b230ce49704581a49211b2117c12d063d071611781c5031e2792117c22f038a063c4fc456d8a523ebc54643498fc20b82117c349045d159e37387d88a1306ec9f644bf98ca125c627422f838a08bc0c78a26845f063c0e28a2b038a08bc26b84bf000211e405f83cf14421424505452389263152284c65f0926209225fc1c5139e142437884be8a13273c0b585090fb232c40628a1f1442402450e80b70aa114264e784bf9452053450f422f831e06344c0416d82da30a2073c38b0d5208d41ae84d702be339c3718825000a1f7c3f087e90ba2197c2dc873b0e7e0bfc11780e702dd0e9e42187e119fe39fc5f741f5907e04ba0e2c1f5038a27c20fac1f5038a28120fac1f5038a2ffc0c685c906de0a641d390690366270a215c4d709a62b3a0fac18d038a297c5ff836b056226340348a350fc20ffa0e2c1f50856492428484d7085607d492482b100c21bc44ff844916920714249862b1412047c32b865f042227dc9da852283eb10ac35984bf13c21244236800d0de20be425281f513c627d43ec80bf0cbe27ac2b2c493214112fe21584bf0acd14260c6897c897f0634252846d001a0be405f837d074a0a5c82789cd08a3197c66b442b885627842288479031a0dac15889f312f6278c2b689f50a1233fa228c9f3139206344bd814d13d110ae2158a070aca12fc291442b885606341b582b10ada160422889910b22293c04c82e08b234a240d98299138d11460c684a506d60ac42c882e109261f8441280690cae197c228897e8b23063414c836b056216444c380690fc20ffc517459186d60ac427792890c8232840d989b5137633fc41f82ba8b031294158837d14c61604850858d892e28da2c0c6570cbe114450c457d8c824da4650869d0d460ab42cc86908adb03cc37591a6885710ac2b3c2971395159694e8a0888570e942b280f30dd64aa465c859f085626ba2b2c3a5052e413c4d784bf13b915861528383276e45722aec4f90d520e2411a83571afe1cf47d1883f0e764d0447e82a3024a0c2c32b852c84bb138c353812f00164e0412e4019826e45ca00ac019002a054a14ac5cb0c860a5204ec039013a4f222adc4e50c62085a2acc12d0cbe1252157c4bb0b0a0a32083c2af020e47f22a9c12d255e38b229dc2a323a9145607280fd0889108607c851480930dd42749229009108f622981b30842366411e810489770c9c564923b096200f2091c123075511b6378847687a71bc40e7cb6907a641b20a4c6e70a76073a068c3270dce0524842868101a109de7e980ab09f6)))) (q (q (q (ReplayFast.packedGroup 6 0xd8c83c82a9094a13cc28587e11f4e111c08184a512f2273442c8385013106b625284f30a161f8439f8424830f26ac4ba8995029a26820b6c4a501c600541368a2706c605a4279898d0a161f843f4873f057e05b444789dd149a076c05a80f901ea41e41548a19070a494c2228d1a82db2634252873f057e3e9c0b086a706c2342447482a30552276c1288793070a285a0b4c0391351040e081852882a700e4580413b822e41e209acfaf0a52299a090c0390325040e30e912881c7102c4e14081880a1f7a03ecc2b186a13441f980e280bf0a6c4e6405b89e60dfc9ec802280af04b4122403389420a3200ac0810072016c97b8193022200e402d808125ee064c00a810d07b20ab40198d3f249e0b44032813b03f90056040803900b600540888053a5ee064a00ac0810072016c0ae812500ae005403e80331faa064c02981e7021a34fc1ec86450c660ce41a0807505163f4c02f8b6b063e2ba200ac01500af1aac02d82a92436045402b91c50206064a06dcc8d165e124c9618c408103036c01c81930222057429986f9024202040a189c30bce080409a81f2827715ec10641358af60f0c30440818072064c088815d0242005602d8015265a0ce415580808243048406dc03900b6036a090c2a924360e5c01c805b0a662e7c0c981111b0e0f64997815d263608dc325817927b605141e6939d10060a0c14086f90c12403c96841178552486c08a8104810300540a9932d259e0204872411582d2130a06dc0331fa903261cb82a92306486c83d81eb2412453498d860f0006024e3c6811680b70db480240439a364f7c1c2816c8073010c01c80e100b610641ce88f10276055416f83f9263a491c14782890bd60884053869e80b718bc0644043831a00e4021818f01c24742021c03900b60dbc049804301b623c409a813b02aa045409090330be217ac03182dd05be0ab419b412191e205541b7905d0a5604840c38781040e018a0c3c13b026a0e740b281c70526090410a412186de14141ce92cb03460b7208ac8f106de0e740d686450c6606bc20a405b8072016c049804301b623c40aa811507a2471c907822d07f1045601c80db11e20554021805b012614ac82e839d26460d0419987a107f24cb49ed860f024206bc2c181fa81b7035406d81052409024e154813d243623c490280d50209016e28290fe8073063489580c5007233cc8ba8ae702b2071c3c0805b042619043804043827e04540214039a2ea00e41fc932480730a146798159006645d48e18213084613ac9f5863f0c5e08dc0c3840d0072166405f84ef0d42024c102847284270a149f591c3017e13bc2ac850c83f702ac96893e4811b3d14786821303f63e1c0468f2c808708ac021447388e61432142c6ab06de140c154813d24360a1483d824103d6041416e45038a0618ec287878119e645d40e383bb248e0074573457d98b633fc614450f8a0618ec1b7839d01c233cc09a813b0359131e2638a3a8a07143c1b791751fde140c1a082dc8a1f470c28791590232191c894450fa38602fc28785598fbe20fc530851d99fe285a239c7df107e1472231c4d105c210e488b442588c6287a205c29b13b50c4637190a11a360c4492940a382c2142c3ef8fa30fc20e3437190a111fa4d0417f85a50ad21964239842522a2028c2054545986a490c6164539824a1d5a1b3c36306cd147e9618ac481b32b5c9618ab280ab036406f80548a134d643f040c98c7e032213ec6e51961032613e81af019106c686181b0841b083465e427d8c7e18bc349827c866f06ec0d741ada63a0cdc1a0934680830f441b6847505120a3c2ed80410c9206b219bc3372639083e30285ff041e090c1474475868214240854231a56608c20edc35d09ae05ba090d347024211d20c3c165030d015602a81db07b114764da8cff138d0b761ce81652186018c16e4415a7e240ca1dec1eb21d50afe639848113b909f60d79032840f07847d441d186c63f520a4c51f0a3a1a42026cc8b2586310a016c0bf077a01340e28069040e05240c8930900020e24279802d13ba25e44ef836105763e8c41f818102fe3434113827d024a195c0e88538805b4c241c484f30a8a10547d1883f057e06040bf8d0d044e032c09286570b9e1cac2ac8fe30dee00b220ac73d106635fc20a4559931a053452f45459322053453141498002081c0c886f505f20524047c0c514c2263404789da8a731cac4e6408f816e35fc753873d0e7e33dc0478a168a372c8c6bf4207840e00040c88975132a0f6e0a689aa840f064417c8149000229d410387e10e7e35fc580420789a60f6a026c0690a360ef4026831d14810136984853903220e242798a45130a290c1038873147607c40c0817f145a033c24c804c8a730be4520451b838a268223bc36325690ef61de80be88d30dbc31d92490de249c43ec86c5178e2afc62e85b10b6a31321dec069038a11dc23483bd000200dc279904f08960aea248c9d509322742234c469143d11de513847700d1123e279850b0fbe112c827447785622ffa234c297040d02661b0809888b704642c5404d89e60d8426a850b0b8601343f041f186c207c2210cc89093231e201bc6eb006d0f2626a84d714ed0ef600090fa876b135c2688a7081d303a439d43a789aa1344598409989e6494c68d850b0fc21cfc2604069801e) (ReplayFast.packedGroup 6 0x2041c683850a89020601982f90292018c065813880c7179c0a982770519017e065812500c6057202dc2f90292054c02d8c27093230aa02dc5a300be08ac0ca805a80bf06e49c7405ba5d204440a9805e80870444084819105f20db402184f30a161f7c7d1805b071a42849a08657024a12342d5815d1af605e202dc4f318e211f462d404389e6142c3f08fa725d206440a982f902220db4923804301960f44031810b02ba4fdc15e404f8076013c29980330292064402d816d0065016e279826d0a161f847d38c6f18da4884279891b0765013e01980090322024c0c481911862064446683850222346c065801f87a2068c27485e7003e083a01dc0330076016c05f804f02a60204299837f01d2027e4e692c3025a0394929408180b600ec0748533013d016e01d80e900660444027815303224ba408489cf00b602045de8499177502060198111007603a40278153032204244e781af09e606c4040850c8363450c5a841af806600ec074804f25d206444e784a1006604440a980e900bf0db4031815d024a0c7a02dc37f02a613cc088836d0a164f7c92987df019604940ae806300b606bc02f8b46835f0c5c67b8b5080c7491c1e8810b00ea0af41468339070e0b62027c03b0012013c29980e909e64f845f2850b09722f8c1aa8345177d00ee01992710012018c05f8015007606bc1bf93df24a6032c092812d26e62efa031c063035f13442698bd680c70c0c03141a389d2493c2df81b480c700cc088927127c2013c1bf9253024a13cc28587df00120db40ae8be5107e3e8c03183930672087c111823082a704441b6816305520e5c0d89208813f00cc05f8191179a027c1c690a12586494c32b81af177105260c88c60822f0444274810d0c761dac1dd8c67263e155400e410394c200e400480bf0972036a074c4d509a22f6a027c033007706445e440338072045c019804f0072045c0198afd076a03a41198af7070200ec17c820115fe195c2b2403b822e054c019c0e90076040c074803b03be18ec019811705f21bc4072842d17a604c624992c3177903965ee849317c1027e5e28493178d00ee08b93e1006713cc08b80e900660be4236800d04022b3432b850b0fbe3e8c41f8d0d17c238b45e04033822e03a454d823309e60dbc26b850b0fbe3e8c01d85e50dce0c0c06884bb1592161401981f2807713cc26b850b0fc21cfc3ef8fa304660dbc01d8bc90a223e5c0a4812501ea07ec5df403b89e6135c28587e10e7e1f7c7d1823308d62f249ef85111f2e49e40a4806701ca00ec04f81310e6a23d41dc414986a60d145f24117829203a41b781690c761bc410086c50d4615dc2d185f5068642f2049c36f0d56045c904863305524c6c8a6921b072e051411f8092829303a41b7814903450746279850b023e1f7c56d847f1571068e0d182cb03462b4c0d181d106a213cc074836f09a2094c9ef87df019607e456f834523b22ad20e8c0e90466074417c846d001a2afc28f8ab083a308cc56041a381d20dbc0e881498c760be423686f1001a080436281490b7e1a8c2d181a3217907460e880e903fa081400484b9142d08161ae84d708dd07f60fe8421060645620fec4d706de4f7c06581f914c107ee15483972412460c1de830683f3179437382af17510746074823303f2074463181fb05f211b462e92c3185507ee1198c5e83a3135c074823309e607ec1c681fd05f2080432b90a1092611a40e8420186de1bc431d86c709661b1434d90c10a0107f60748233144d07ee07481f9046628aa0fcc4d709e6003418180551362142c3f0873f1afe31620efc36f0d56045c1f04063907e3e8c7fd83930482090c0f081df00c604141fc41af824a460a05ac3970169040e1cf86e50c7634cc13e84b10dc217d435140e9807203a44ca80e912f20ad41368ad501d206bc0fc81fb020613cc4ea89df13b6006c0f8821d0926343428892e3017e0bb409089cc83f7273c10189da83f306bc0748ad500aa07e454b8a9106fe2a6c3759243243e2b2454c8a8f0cae10ca0fcc2b500aa09b40fc8491020507e62798bc503e22f24921921f03e713345e3410386fe0d8435384f302c2142c9ef92530fc21cfc17f82a1098103a607480390326080c4d440e982062b54279850b0fc23e9c0f9898f06be1af429486a70fbe3e8c0b082b5131a261c101861f01d226020f9c10315aa13cc28587e11f4e1cfc1ae81af0ad61af2009c4f30a161f843ef816124a6346c17f873b00ce004a0d7c039012a297a084d2e90cde42ec2f885eb035e042499d869e81d30dfc9ef81f90a2207dc126806701d1040e0818e2e83a3148c62b413b8a7a028a090c6770afd040e1018120816b07749fd40558dde0742027c5331605011e154804f0a72340a00ac10317bd002600a80090d560dbc05a813b022204348e2833906824ae4023805482770024029c36f0072014a071cce705c22a5a05ac2a90275002600480e30169002652f8009023244a430e803913b626a427984a50359079e24b8a34801338bc00441c7832212fa0d6cfe70a51061e26a84d7153905b60c888cc8207124c5ec400981c6002405ac191144d0026071801500720ad4252816d088e04640c384f30a161f8439f81ad06c641e41548103111e27744c78a19057e076c1c280b3016a494c68d812700121cb2081c2b50232)) (q (ReplayFast.packedGroup 6 0x14c02c405b800a16e40514059856a000c2d08041056a0024001802d06c60164154936900b6124c4c3836305524da45268367149d016e1c782a906c60ad401684ef0a161f7c3f091d713220ca4531405980120ad4001802d00b2124c18e8a4f2586284202cc04700820ad4001800f071200b4929812d143225fc0738a1a808f000c00480470612011c15a8003038a064c1548041056a0024001802d08d60d8c9b4805901c60b840728bdb06ce2a5a02cc38f06c60aa43ef87e123ae2f9c1948a9e808f0ad4001800f001200b402383cf2612020424b849317a1014e02c8008803b0e2400e4047856a000c0e28193056a000c0078389001200b4235831d013d010600482b5000600b40e2800f008204440c892a307c2014c02384d100ab016c4ea40478102124c02380548083002402084cf009b1bc42b740418086002415a8003001e0e24016846b009a08a4006820108da195c02080d9092611ec0e8812d1561010623580411cfe011a020c2970081011e14b80471855013600482b5000600b40268497092608a45e8405588d604c4072404d856a000c0078389001200b4929812d001a08042368657104a2f02021c0090de618ec35185a3075900e6277850b0fc21cfc1c49253025a283c6bf804c80130ad400181c5001201f402a8009056a000c0e28039008629d203ec19121f500e615a803900130ad4001802d03ce01f402a82b50006003c00484d5002b277414b8a28801301f402a82b50006003c1c48015005a13bc28592530fc204b47d3800906da023c14b8a2914161324294408f939a273c4ee84ab1941002615a8003005a13bc28587e10e7e003c1c4925302521f7c68d80cf019a01f402a8015088e023c14b8ac10602002416a8481123e0402047c389056a2a6c180800902de05c447c810080fb0ad4001802d03ce064425282b5000600b4007838924a604941b1801503220154223846b00fa328439582250b0a4c24875407d8712494c0968a19009a219404c405580fa0ad40018055001d02061c49253025a282c14b89cc80fb0f1c00a4063856a000c28a405b852e288200ac2b50006003c00a805593b60a5c5134015802a013e0c8898c809b0e24929812d12fd005615a8003038a00544d44039800607145804015802a135c15a8003005a11ac007838900720aa44ed915919ce494c3f081250e7e0b5414b80f5144e0d8c17440398712135c235801fa2b2494c0968a16802b0ad400181c51352005406884d7056a000c016846b001e007c8ac848e803f0ad4001802d002a0344154838f003d00560b582b5000600b423581c5002a2cbc67387e10e7e4fd200ac4d7056a000c016846b001e0e2400a803922b2494c0968297141500e637a9309056a000c007838909ae05ac016846b038a036c0479253025a283a00fc46b22b2339c3ef91d714c100561c4846b002a0076929812d1399000e01c801f009a013c0018423251206ec0dc801d12e9014e0ce805a809f00e4026816b01290136001816880870f6c59540418fbe1f8441f873f1afe15f462b402f906620ec7d1871502fe00267d186a702c206040cc84c08007007c00186412512108c17181bb00120076453801d20ed002601c801f0006108c0c992890376046432083f905c60d8c1c89369055a0aac0214003809e000c5fc84d514bd000e02a837f005e013405f801f02320024001836d009e13cc3ef87e11f463e9c716818101960f44029920f0d160f5c02083391b0e18747c58a1880ab00bc0268191009e13cc02a806309aa31b2031c1c70a150156017804d017e007c08c8009000606443ef8fa31c5a30c2026c01f08b600be01c8721009e2b745fc802f0072064c00f87e11f4e1f7c004804f023201540268a6324422912026c39106c620fc7d18ffb07260784029402f809e13cc0c3850d001213cc3ef8fa3009a02fc03182a9072e07749e0921b060e4f14017812504821c340be40639c5a2efa026c04f00120ad400f80b517c6013402a89ce809b1f8439f87df1f4613cc2238063070a05fc0c08a9b11ea0132031c3f1178101360338127049d000e1b6804d00064532029c4750c6a0fe2027c01f00a60674027405b9796064a027c01f0c8e046400482e31a0a4a1c1fc8339055a0aac0dd804380ea145a019cb1f168233fc59a401f8072007c0198043009e02fc02d82e11345016e0a98fc10fbe20fc4d68cff1335013e01c8033003e010c08b81110212013c1d389ad0ac633ba027c7e11f4e39ec4d0404d86da0aa49e081152436488c0174043803e05a201dc6eb2475007e019804324e2496c01980430322054c938801f017e00ec7e0804f00b613cc02f8493009a11f461d405f89e6142c507845d1435016e1bf92c3025a494c2498a4e809f282c023c385258604b42088c62808715cc299801f006602fc021804706fe13cc088836d0206142c92987df024a20fc064851d1435011e1bf812d22b2494a021c0330012064400f80bf09e626c428587df1f461f2c7168533136201f425c804718c5007e00f82f924b600cc021801f009e1284031404fa5d213cc38c815306fe13cc088836d0a22017c0c0401f8ae638bc004803b008613cc019850b27be032c00f87e11f4e002405a83510a66013c20b8a0e803f044400f404f868a2982021c46b007600cc02782f902a606440a4804300b6) (ReplayFast.packedGroup 6 0xa6c09287e90e2e039200ec0a506ea000c274801500be0c9c3738d3f0a4e00f48444015807e017c05f84f300c600547e08023052e0072011c0d1004500fe05f8003001e029402f803f165e1524277850b0fc21fa47d3871701da2cf4007800309d20dd44cc85712536031c4cd403f801e017c001803f017e003c277806301c5023e4d1805d135500567e0801480c7066c052403f962e2ca459380f105c21fa438b82970ae200fc585405f801e07b405f80cf01ce017c07084871481017e073835102064f9c083811500be023c2c680d880bf4b0c9f3800300be018c023807d0795045e8ec8832822b4f9c1a88a4300b628b2083ca4508fa298a081c19d0149039e052800f134226a40ce80e388fa26aa067c00f019e038c4d440cf817e003c0f683510006039c0818107022a023c0674115949e034453141079486034451d410381ce20f40528103020e4b0c0128a1102131bc403585990cea1a82083ca4f092601ac9ef80cb0536413c1e889c682070dfc41e8a4514764b0c14b806b0926283c4f481eb0621039e41e800f000626b44cc89a307020024249899b0dc6047c073929a811f023c91040258d520dfc0b082e10872124c3ef877b0e924f7c371811f24a6101c20480670ad20092080c07d0f2d03c658b8b2700ba2cb2076d2211f16150458b40e989de28a450e84d5092e142a073c6570b9e0fa419040e5800628144e18571142e4dcc80c40e181c21f7a071c0bf01c6038614b80e081c71f7c1708a4a81c320fc530851d23b227c206dc0531431008e1bf84f306a2496c52684930046494c9ef829b052e0c4c09280cb138a27cc9b98a1881b30dfc3a48cef059227ca068c05d03ed033e92d837f140e293402382e109261f7c3a4848480bb017417040c98702008a05ac38d07123002052c00f0325028e0518c8118fa0bdc61e40a3a5021bc463f81cf187d027e09b8106812b2adc6b78ab280af210c3a587e100ae142a021c37b0085024e152832d1c59023e2dd883300fa001202dc6a9092e016a043d11b04f2021a040c14102b901f67d1883f00af11c49a0404386a60a9402140538626015a01fc1511635005614b8068801f063c0c68003002a003c029929d26f203840c18427093a00fc05f40538bc60e8424d9379253a141487084cb11e241740aa907f15764f5201fc4ef27d614343f0873f131a29042128bff067e03c2007c18f00a6003c00a8165017e13fc09f818d08761224855858301da470c01f93eb0cae13c42868e7719ae1f84209873f0cee314201fc43b007e10a2029c00313be28240c7818d1322014c522400f831a003a031c9fd140e15344fb4053945635fc14b873f13ea1e6489580418ae2286a007c18f0082003c4ef89db09de005400189cb06b2135c4e78e770a1a195c3f087e904b2014a020c979001f063c277800f09ae057c00180630a1a1f843f4873f0e2e10946bf81db09020104522406389ae27f44fc80b724be1382007c18f001e264202ccac100ab002455a40538e2e277490181e2809b0ffc4f340479452002450c404186ae1aa41c0824b03c5003e00184ef094a14343f487170fbe20fc4c0800f1cee0a5c14d813d0cae01044bd40438626097200ac18d002900765d28c0708fa302a00ac01d008600540c78c5e802b4a7400a4043808e00740214047803a292c6728014803b005400e818f008e0ff45134047803a005402383fd2031011e8e1801d800602fc17087e10e7e00740c78322803b02fc17087e10e7e00740e29361247d007605f82e10fc23e9c39f8015000600749b08ce5140900764be8d6f2696263a00ac01d031e005402a89ea803b470c00e8015031e288200ec0bf003a0054021c9eb052e275200ec0150006293c4ff80092256284200ac4d1002a007402184f1008e497c9b04047831e000c4fc4043831e28aa00ec01502be13441a9801d038a4d8407f873d0e821cfc41f877f0f321f842b882e1017e04fc02186a909e20e046298cef044e195c2b48499211a10dc3bd85a7141a0e6418582a30e76029413985d5101e204c11c87d70492199430682cc80870e94827401d802a44ac00e800305c21f7c3f0883f0e7e4d840218cff13ed010e9b08a08802b00540c78980802b48fc00a801da38602fa00ac18f00060b843ef87e9107e1c5c895800f802a003c00e4041a48225da00ecac519fe2ac200acaaf19fe2ab2007c57112fd002667f8f9b0ae1000e00784cf002a002415a8003038a0134233400f801e0054031400f86c6002400e8009063a0ad4001802d001e124c24b8015038a2c92007c191056a000c01684ef0a161f847d380430082005400481c5001e26b437b89ab01ce1c3c537861d0859010600a82b5000607144ca401d872a120a00ac2b50006003c0208047003a13540c88014803b016400e805300f9016600e8053056a011c088836d0082000c0078389005a13bc929850b025a1f847d382971452282c1ef870e803b007415a8003005a124c00483cf13a9007602c82b50006003c1c48009005a494c09282d30039016615a8003005a016424980470012275457789df2586273202cc2b50006003c01684ef0a161f7c22589de80a70644023c04127d6011c029805900fb0ad4001802d0926125c0078009079e0a5c625405980a6016415a8003001e0e24004802d24a60494169808080a7))) (q (q (ReplayFast.packedGroup 6 0x3e9c8c28f971f5e400477b40a78fc21fa4052873f0e2e4d842b88c4281470adc0504027804e028a052c3590fc23e943f4401d89e2135c00e40a3820a0c6a050c38b0d520952046c4d50d4e0dfc2798161069e446c28682710fc21fa43b68fa70e2e4a5c15c88f281170c6409140658926118a02dc3971729013e0f48290801f167c007404986fe02d201ec16709d900b615a802c80730df43a44023870609aa00ac373273d004e19d8172801f17ec20f400780720054003800f0322265427980230026277428687e11f4e3ebc4e8861d13b61bdc2164039802a001c0078191132a13cc011801313ba000c546835b0a1a1f847d386bb1536187437b842d1525004e00a800700262f2c4ed402389ae134c54a4015802a28d40118007002600545e58a37029a28b200ac023002a00e40a68a40807300f400ac015009200e452f4049802a297c00a8023000e004c0c8800306d21bd4272922b018a28144e18f99034d005600a84f30046135c0098007179614343f0873f1afe290a011c049000e0644011801509e611f45634049800e06444c68023007b135400a84f3000e1bdc216861d035900e600380150026064400183690dea13941d886c7246e0de431880650b3603ec2c3808b075e056c46a84610156032c25281388047008c02780068047001c00981911796263a00ac0152612001a00ac00f1352003c0038013179626ac4cf8007002606440078bcb07921bdc21680150c3a20ec09a4015800e064400783c90f2a143427889ac8027004c4ea80070322004c01180130072005201dc359007900e64bc89d106b2126401e40158026001c0c8800f00062bd453393610e7e1f841fa8af88027004c52580070322004c003800f002a2b544d18a4d0dee00e4294861d085a28ba01cc4f31fcd005600386f306d2004c0078003134627fc4c3816106ae1c7c26380c5147627ac39e80b7046a0e2467c873b054a4efc5084013800e0644009927d001e000c00a84d11306267c4fd835d00750056009800f000600541ab8039131a00f6268803b81fe00ea01cc9752422268407f803c8027001c0c880130932000c024803913f5012600380130932124c1b492f7001e001c00184a30ac602fc4f3873d0182112c51c40398432260a009c0070322001c268800f0dee00e4009804923a64d82024c003133213cc28587e1140e27ec7d3842d0c3a15b2009c0070072004c05f80c109a20e94007800312fa0124279850b0fc23e9c6b7898e809329e41828a76802700e4268800f000613bc17087df0fc23e8c39f8fa700920d749b081db1afe05c44cc8a0713f603e407e805b016638b435388e91f5e187c17289f704a2487c009838900d10126001897d00ba263a01cc0070dee1344001836925ee031401c8eb30142072491a808d00921d7a050c6f70b461a8482882570ce601947c4408d800e3d141b4800f0006072422092351e5a01244bf827514c900e6268800f011a00e49b0873f0fc2142c13f81ec8073001c1b492f70dee13441d2800f22a6151c0f6850b0fbe20fc05080bf007225ea050ca7907d629ca046c00f000600564be8999002a27f2024c08d1c1100ee27985090a1500767fd9154802b13cc269851a800f00545138015139e0054007801d000e11f4279899c800f001c00a8a28800f0294051801d002a02940ce92510c3a00ec51080a524a2187403585990abe35cc2d886f109de000c02484d305c2124c21c841b0fc21f0c22b8f0d1f0e001c7a2403b8162043451080f5048d007650f8015803a00544ed401d803a13cc00a89d309a6143400a803b0046028405f80a50fc23e9c053918b0c3a3e2c4ee40a1802a00744e984d309e61434001803b210e0074279801513a6008c1bf8161014a1f7c3f087e91f463e9c38b8511030223cc0928319014e044c0ae89dd0d4e3e2c0df861d05720b0c16085b308ca1e4c69d9127014209c437e8ec71d921fdc24b8594814f27746b789d48077029401d80a3896a02fa01dc0a5033a00ec00a80a513aa124c928861d08c60f144e8403b802a274a011c0031395007600a800f1329005600e84f30046134c00a803b00062814201829b0ae2285c0a284a101c900ee011801d09e6134c201803b003a029400a84b509e60a5c2b880a3020e490c27e89e28147007401d8571052e008c0528015096a13cc269847d0a1a27cc1648a1880bf045c910403b803a008c00180a5002a12d4279847d140d007601d8023002a003c02f801d01460a5c14d85711326266c0a286772482265a051c7991f4e3c4202fc00f0006266201fc4f1019100f626983c5093200f43f085070952129c22a403d8f7a1f0c1a540239482029400a803d23161874001800f004626844fe8a4309aa0fdc14d8615141e15d4056403d9476000c4fe800f004626841f28a428047290400ec0a5096a005605f801d09a6005401e81e7004500f600a803b801e26a200eca41002b02fc01f803b06fe13cc052805f002a00741a88003007a0bdc03185bb052e36c4034831313c5018e06d8a06807702fc30a803f06fe029402f8015003a111c36680030dd6487c01d85e5159212f432b86670cda10fc08580a70b5e16c40318db1141e0c4c4fe406398420a74051403f801e4a6c01ecfc100bd00761ba81a0802b007492d8015007e4564011c37f09e64f7c929850b0196) (ReplayFast.packedGroup 6 0xdd427480070a3a006e2e4821704764e649a9400581b200b400280490036007c0e2800d13ca25ec4f889f5070202b44f980a50099012606c801b003e00140e2897b005e27aa00fc02d0036129400382b1003e0e2c2788005038a0184024806d001201c428680a512fe0a64870809f12ee13640ab40718716001c158898d014a079c187406d80c2012400f838b000e0ac42788005143e0aec41f86d319fe195c505839921c204f404f80dd01ae0c2c0ab806d06620d040ae93831b15012600382b1000a071402e835b003e0e2c27880491476261c00482bb02be4e3450880a10da60e6409e853a80c3007c00384a509e200140e2807100e601f40308077131d01f6003801f000a0714252807100e613c44c680778a1a057c1a7838b0fbe1f843f4873f0e2e2d5405183aa80e728a40308a2680e3001c15880ed00ca263c0178a4c80cb1bc417a4049800e0ac44c0802f1441007e00281c50036003402480e5017e13bc016801f06fa1354071899080af003435982e48093006c00281c5000e0ac401c800d14c6018407b4039801a293c4c8802f81ce4d82016c18f0009007e0068a2a80370634002c01b000a265a00dc005003e00bc016801b09aa001c15889a912ea13bc4d082bb107e33fc4cd83b7133a02ac286401b800e0ac4277897513460b8402e801b0fc2266467f836b0652266a017c007003e00141588975135626a492480610de226644d180b3089100b6002800d1359007e002800d135a0e2c01689a30322267400382b1003e26ac4d4802f0c8218b431e8999042214bc0048525133601cc0f2809d02b20c32017c00503222674003811d022600344d6820b08c900b600382b1001a26b400f89ab09aa0dc4170849300ba1f8485089991f4e197c088819113364824255899c803f11344d44005800e0ac4016800d000a27d496189f10092278a00ac4f300ad001600a802d003e01dc041807d000e0ac496184a5088e00bc0328005130625fc24b83b700722602017c4a5000e0ac41c492c3088e13cc0388361005e3ebc30e800513fa05dc507400586c21aa41c484f302c20aec0cc800480e325f41b5807080cb0ac49618985141e01941db8a1e80fb129400382b1088e26344438a41000b0d84354838909e6058415d8fa3107e01f49a088fd0daa1b4c6738005013204ac06685d30ba219643f085b701120fea041c00705624b0c52f8049143101de0068a45001a001c1588a6109e60aec7d18e2d143601261db8192805b007c00a802d07520122034c09701010126003837109ce044c0bc82b109e600344fa92c313c6027c28c808100ee279c0cf849722a900b606c80070322005400f802d27ce01240438067a5860dc406381131416027c28c808100ee03a40cf87de809300345318a2b011a0f3c504402da7ce00b407b401f802a007c05689f080770f74003401f800e007c00a83dd00c203dc252802c803f00540ce89f1002a007c0ce80fb032200b60438a26803f00540ce80f6802b007c00a802d00d227ac4f9939512f500b600a801f005a2b5401d8a4d130e21dc00382b100924b0c50883b7144202a4517403b802a007c01d802d89e600341728a4f1322298c001836b005a07c41708e2d0fc20ca450d401f802a039405f801f01060644033408380d227ac02e89f280cf496c01d8087144100ee07280db017d007e07280bf24b6003452789f514c6001c02e82e109260e241b88a090fc2494c0888fa7025a286c0c89209095628aa00ac0070562007c00a808300d1005600382b1159a00ec02492490de200540c940498712455c3998d1a80770e2400385c906e60ac40068a4f1322124c01d9253141204b450d823d138e0a6451586f522a5007e07280bf09d2001c137844d042e187407b800d0092039441e91591a36494c85086e313e22904525888700ce04a432e86590ba2033400f40f7801a298206dc1ff05c101c64bf80711319022639f835916aa0bfc07b408393d600ec4bd406589aa020a00fc17b00c9003606d80fd00060dac000800d05fa0712006c0fd0a6603f4001800d01f226a2006c0ff0202003426a80db00d20df407e80030112000c1588a17025a079c929400d81b601a4080837d01fa000c15880ff001a49241e793e7135628641cd8a4c801b297c4d480fd00060004158800d0ace03ec00f410181fa000c98482b109de03fc08084d50a1a1f7c7d18ae31339040698480fd0006289c9248a2881ff131407ec0070112036c50240fb89a6290201dc493007503e626d9309095e14ba06dc0db000e022637590890cce30142f180890422167c304406380c626aa078ca2900ba2882076ca4b0386039e39f834881b7039c9bc80da81cf001c06d843505f50396000800681c30c8c51040db81c2036c003823b000202fc2778a4105763e8c90780cb1cb63fac4d440e181c2063406d8a5f000e000405f84ef09aa26344f8837d01c7029428640e181b6297c4d4808d13e1036e9848a2681b30ac400340c98b3a0322068c4270b110056224862b169217249d2833b002a06ac8ed40cfa55a1a82060c27b0181032603986a0818f139c9e5409382c2024a060c2a5070a154a059c61d016502d609684948167124c16d40239c5a04b40b0834f06260a9401140ad80c2001a054c37f09ae125c1ff80a90131020e01c8101010502ae3f080070e7e)) (q (ReplayFast.packedGroup 6 0x63401289a680470064001801d0002001490f8a5d031a269c51f802300be2762011c001000a06344d3921f14ba2cec1cb835b02c60dc411d845f0046022c4e0402589ee014a011d39903ba01e403a401d8002296c012801d0046063400089a70a6e2852012c18d000200946178b2125860072012c00118d2008e0848018803b000400c8005003a008c6478b3900020d3c27b921f00a6311a011c00500024a0452e401d800231a49408c6a800b00044f781910002001400c800d003a276400fc001052e289200ec001144a0004088836d053227040d9831b0b461e840cb826080374b0c52e40158002296a006c001140500160c68004800f35bc52440058002269c00089ef0036001400680010d4e008c50a80070002005414c89c08037000400d8005001a29244f7858f14b9006e0028019001a00044f786a700464a7c50a40198002296200ac371018e044c04f80690a31003600089ef0002296c0008005134e05840068a5d0d5229649288d730de201ac22686370b7e276400a8a15025a197c1898560802b00044ec80c905362702006c43500130004003c29713b100160c88003944a0006002800100064a9c0008003000a00ac00f4001800200140038009002a14841b2871f001a063c00c9367133100660008c22802b03642778001002a0aec4fe4015800200344fc8a05070203642778005000e08ec41f8cff242e089c4fb86570b9e0e5c8ec805b051e4f3c00d8998801b00040068a088013000400a897c8003001c00080050012001c00292a7003d00261b2871e800300040f380d88003006400e8005001a001c06c80010476002467387df107e00a40168391004a3fec019402d81b2002467387df107e00a467f87e1005a480c20e8a0a805b036402380298012036467387df107e3e8c0038001001a00a40128c491c5a00ca014c00901b2339c3f48717001a0104515400981b213bc0028007047600540148009072200b426a850b0fbe20fc7fd8cff031e29aa016c007000a0e440c7802c801300a406c84ef002a002426a850b0fbe20fc67f897e80132b0c0048ab6805303642778015001a2ae457084d50a161f7c3f48fa30e2e38b42b88a78804b00141588365067a339a00ec025000a0e5c00c800701b208ec1b2818f0052339c3f08fc9005e00744d5402f801a298a014c005000e063c06c84ef072e0054014802d09aa142c3ef91d9076e29d2016c0050476005453b8ffb0fbe0d1c5684029800e005400683b715bd006e06a82a68033006401d80290036001400380d9005e135c016402f800e036400a80050566016200dc02f000e00641ee800700520064272803507a60e041b98015000a10ac00d86e2806b001c1b98015000a2af4269912b14da0e3473983111582195c0f586390a964092014c029005f001400384d701b200b667387e10e7e127c05882ce805300540068990803f00540c94019802a00140728acd003202fc277850b0fbe1f8441f873f1f4e007c67f800700520d3c1c0803f0dc60c642e7802d2732029c04a402d805a00bc0528b92805b0054540805d150d00a60028019002a2b3407280bf09de142c3f0873f003e001c11d87df107e33fc7d3800d005a0e440148365012a3fec7e48033831e00ca016c01501c100a639f801f002a00148ec818f01dd007e00a800d00ae061200cc015159a001400f84f10a161f8439f80d900520e0408f86e30cae173c00c8007059e0acc058849f00a90066002805b03d60e5c003801906e608ec01a845f0a26099c02882628053001c00285210566289a012c0152382001200fc0150072036200dc5cf0035005e0878017015d005600f8163000a001c06c818d032200b40148049009a0e0400a8999135603ac26a84511335005602480d9032200b49618015007a0f3c4fb401581b20124961800502c6001c0c68191005a013401484ef24b600540758a0f004a284200ad25b002a3e9c35484ef140e27fc1aa86bd0d76124c012813a809b27e44ce80eb2586282a024c029000a001c0c8802d01b206340b1800d1412298c4d680eb09aa08bc50d4029800a001c0c8802d031a036400684e90382046c5048999258600a44fb402d809200b40c680d9009a0024030803d13360014003818d01b201341a784ef005a0ad4024806127ce00f40318371022608ec00a8fa70d7a1aec2d8861d064900f60038371018e02ec08984e7000a08ec01e406181b2023c06c800907020d3c003800500c20174508939b02460c644de406181b2001c00280472736496c1a78a4d138a124c18c803e809b01240168007031a036407880671339012601680d909de0014003818d04760dc40068a63135a0d6c02e8a4f09ce064408980c7145602ec0298a1b007b0e5c04f810f25f60202016c0050566001a014c2f309d208ec1b88163072e00f422f8029021e01d40f480df03a9007e00f80d9000a001c0c6816301ee26a450292c305ce285a00fc01f000a001c0c680d913520dc407b92c3142e0e5c01684e7018e027c05d810f03d23e82016ca4b00ba297a00fc01f0d56058c00380d901ee00b43ef804904be2812024d157107a33ba016c005107e14747db8a04803f007c15a8005001a039400385e706ea13a42e482170ab60a5411d801b04224d4c34583d10b360784068401f81b203dc15a8a4b05c21f7c41f80050bce) (q (ReplayFast.packedGroup 6 0xac18b82450092049432b800e80230634004400d89f200c401940058012001405f4007800e0022005c19100130064008818f005a0044004800b001a00a400183530002012c271801700420c5c01585a309b206cc8f48027008a114c2d886bd002620ca00bc02d00220024005800d00520004001837b06a60eac3cb8013907e004a006c4db01e60a1c03c804c8017004409e800d00120dcc0058399056617243788fdd0962062c00b804c801b0054005801d00520024008802d00060e040188479001a04f41cc9395271a00d490b86d5013e195c2e7830b274e007c870815709b2013200fc3410436013a00ed2a90021002e0c78010801300bc008800919ca00ec0c7801e801300bc0088009031e000c0058147008d002e01480110012063c001804b005a0004017800b00420c5c015801d017e07d467f401d873a08ac09f93150fde04ca005c0290022063c001804b005a00041c086a9005e0d740af801d004604bc005802504a245e2012c35d02be010c9ae800d1a121e6200ec0290022063c001804b005a1acc0008381006200bc1ae833306ee012413286570cbe187405f92e9027e003a009ccff003a02fa004c0110076063c004401180ae00a401c8033005a064c0298011002600bc1db804a802700540af804b071e16042ae800c802300b401c803300ae00a41c6819300a6015437b836107620ce400983cf006a004401780b71afe08d42dd81a4802300cc014838d09f201540088001007e46e402886570049014637b8050807f4ba401f80bf01ea14fa012c2110ce6009405a80be80a31a74350862f05ad004e0c9802d0066014c02b802900720e3402a801100021bdc1d8833b06720d8413686a902be00342a18013054a00bc05f8051005607bc18a81d3107200d402c865726d6103c35040599e2e0f8c20040518b4641443508051019d01560af836506c600bc2a1800c80a7064c0198057005213e41c68039005a057c01d839104d2005437b871f04061ca4006802f04b602dc6bf85bb06564b6c39e873f0c3a015434e92930002195c015831500a50026004800280af034c0c9405586660cc41c884f9071a3e8c41f817f11fa0494065830b250a4772003c191000d014e421878326e101460db82f080970054020c0410096019400c404b80720004017804b0466064401d802d031e0e0c11a815f06ba00cc23b80290d5213e46bf873d1f4620fc39d88fd26820bbc296404b805e00040068191005a057c1ab803906d21bd47ea803b0a8e08d40148d7f0d521d12020c0410031011e14d802a80830004378804b008e008492487d9005e00d43808039018a01042a88024808f000c378804b008e00b2025c3c1000d011e378816b0096003402384490172187403f8034808f00bc0b586f106f60314020829b19c200ac02385a326fa00d2025c6f1249200bc3ec8035007203140208701004a0f14751403189ea00c405f4041807202dc01640318032007600e91c3031a00b401882eb095a1bc401a800d272a005200ec02523860ff40c6802d031e000c1a9803b005204fc27f8001003a00d485583cf0cae00340108571054a014200ed1c3031a00b401d818f0006007417c86f1001a0a5c03f8535005d00760c6802d09ba470c1fe818f000600a409f814f002a4e5400692e900a610b402580f503b2010414f902d0b620c5c19d802b08a60072025d2e9045604fc0ae82df07f2003c02581a906720cbc217400fa4ba1a7c007869c80a718fc108801c80a30fbc3cb404d800600ec14c802a80930e0473e404786260a941634041802a072c016403f855a46aa01ec14507ce048404d92348003000450a403b800227ba01cc001147d00d60008a48806700044d3402f80022762016c001131500ae00089c08053000452e4025800228ca011c381012100860008a25142a0c4c50140178b461bc49ba40138cbe0e2404980c108b1001e00c8005017e058c00384e7231610c40eb40078002063400c8005017e00845018a5b1492188c0039245002d001e0008a5b031a269c00989d9147e358c4198019000a02fc9218a5d23b2001a010c005017e12d400c401d800228944ec829713dd004e0c88005017e00641b881630026007401081bd1f86153c0ba80bd017614c427d819521664c02010c01d0026001405f801900f60084011800706e205140a58397047e113c19a4023800a490c05f4021800a02fc009807b0aae007600280bf0032007433b806f0cde001a00ec013031a00849e98005017e00641b8816307aa01ec8188023003a05140aa83a302f212dc1a686130d3e09842d181cc803b109c24640178002280c4f78a2514b629744d3858f1491004e00b8019000a02fc01186770026001a00bc0130046001405f8019003a001c0a283e7087a4a2c00b401d800a007405f4023800a02fc9228018803b050c2bc40078002063400280bf1406289452d8a5d134e285451f834f236a137c003918d252d001e0008a03000e296a00bc48b24ba16ac22180168027063400280bf003213a4061806f03820b142468013003a0fb41798d9d021d007627481c100de0dc41d184fb029e08242454013891a0f9c04285871b3a052c0099231021d00160c6800480370ab48f5400580020074002801902a6269c50a801b000a3f0400c401d8002280c0c88023000600740008a1506b6) (ReplayFast.packedGroup 2 0x32001c000800906da0014088803d229900060028007003200dc005800d005e00a40208015000600040088033077e00e2006c029008200540018355001a00040038009000a044401c84df002200cc00c801b236a1aec30e930707f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31036 : (runProg 6 (evenMask 217) (s31036,get4 s31036 0) p31036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),(R (R Z4832 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨(R u120 Z2877 120),Z6564,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z4030 u8 8) u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5081,Z1186,Z1186⟩,⟨Z2230,(R Z5816 u102 102),Z2230,Z2230⟩,⟨Z3043,(R (R Z6838 u64 64) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R Z483 u12 12),Z4393,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1403,(R Z5219 u60 60),Z1403,Z1403⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6116,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3320,Z7525,Z3320,Z3320⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4757 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5379 u60 60) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),(R Z6376 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R Z7795 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4852 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5623 u102 102),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2953,(R Z6599 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z206 1),(R Z4172 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5103,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5966,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6958 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z505,Z4551,Z505,Z505⟩,⟨(R u29 Z1468 29),(R Z5263 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2509 113),(R Z6168 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,(R Z7596 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4775 u8 8) u72 72) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5420,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2667 120),Z6414,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),(R Z5690 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2988,Z6656,Z2988,Z2988⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4234 u112 112),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1322,(R Z5145 u60 60),Z1322,Z1322⟩,⟨(R u109 Z2321 109),Z6010,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,(R Z7152 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4603 u102 102) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),Z5312,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z6216,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R (R Z7712 u92 92) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z927,(R (R (R Z4794 u8 8) u72 72) u112 112),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5453,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2764 120),(R Z6496 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3998 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4902 u8 8) u60 60) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2184 u108 108),Z5736,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6708 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4278 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,Z5192,Z1358,Z1358⟩,⟨(R u45 Z2338 45),(R Z6059 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3261,Z7353,Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4691,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5342 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2576 49),Z6276,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,Z7754,Z3500,Z3500⟩⟩,⟨⟨Z969,(R (R Z4813 u8 8) u72 72),Z969,Z969⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u120 Z2820 120),(R (R Z6532 u64 64) u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z999,(R (R Z4837 u8 8) u72 72),Z999,Z999⟩,⟨(R u45 Z1880 45),(R Z5557 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6574 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z141,(R (R (R Z4038 u8 8) u60 60) u72 72),Z141,Z141⟩,⟨(R Z1195 u88 88),Z5087,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2237 u108 108),(R Z5851 u60 60),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3047,(R Z6847 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z491,(R Z4459 u60 60),Z491,Z491⟩,⟨(R Z1408 u92 92),(R Z5225 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6130,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3325,(R Z7538 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4762 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),(R Z5384 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2626,Z6384,Z2626,Z2626⟩,⟨Z3582,(R (R Z7826 u64 64) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3856,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4857 u8 8) u72 72),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5654 u102 102),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R Z2970 u60 60),(R Z6634 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4197,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5113,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),Z5978,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6994 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z525,(R Z4567 u100 100),Z525,Z525⟩,⟨(R u29 Z1476 29),(R Z5279 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2513 113),Z6182,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R Z7612 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z904,(R (R (R Z4781 u8 8) u60 60) u72 72),Z904,Z904⟩,⟨(R u24 Z1617 24),Z5429,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2708 113),Z6426,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1096 24),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2146,Z5707,Z2146,Z2146⟩,⟨Z2992,Z6666,Z2992,Z2992⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4246,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1329,(R Z5150 u100 100),Z1329,Z1329⟩,⟨(R u109 Z2325 109),Z6018,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z7209,Z3208,Z3208⟩⟩,⟨⟨Z551,(R Z4618 u102 102),Z551,Z551⟩,⟨(R u93 Z1497 93),Z5316,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),(R Z6232 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R (R Z7726 u64 64) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z931,(R (R Z4799 u8 8) u72 72),Z931,Z931⟩,⟨Z1729,(R Z5461 u60 60),Z1729,Z1729⟩,⟨(R u120 Z2775 120),(R (R Z6508 u92 92) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4006 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5059,Z1146,Z1146⟩,⟨(R Z2188 u108 108),(R Z5745 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3028,(R Z6778 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1368,(R Z5198 u100 100),Z1368,Z1368⟩,⟨(R u109 Z2365 109),(R Z6076 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3294,Z7364,Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4707 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5352,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2586 49),Z6286,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3506,(R Z7765 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z979,(R (R (R Z4817 u8 8) u72 72) u102 102),Z979,Z979⟩,⟨Z1789,(R Z5518 u60 60),Z1789,Z1789⟩,⟨(R u103 Z2827 103),Z6536,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R (R Z4842 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1934,Z5586,Z1934,Z1934⟩,⟨(R u113 Z2927 113),Z6582,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4042 u8 8) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1199 u88 88),Z5091,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,Z5898,Z2241,Z2241⟩,⟨Z3051,(R Z6863 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z497 76),Z4487,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1412,Z5233,Z1412,Z1412⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6144 u108 108),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3331,(R (R Z7581 u92 92) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4767 u8 8) u72 72),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1581 93),Z5397,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2651 u56 56),Z6396,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3595,(R (R Z7832 u64 64) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z4862 u8 8) u72 72) u100 100),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2021 103),(R Z5660 u60 60),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2978,(R Z6640 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5127,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),Z5990,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7016 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4580 u60 60) u100 100),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z5296,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),Z6196,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R Z7629 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z908,(R (R Z4785 u8 8) u72 72),Z908,Z908⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5438 u112 112),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2734,Z6434,Z2734,Z2734⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3983 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R (R Z4889 u8 8) u72 72) u112 112),Z1105,Z1105⟩,⟨Z2156,(R Z5715 u100 100),Z2156,Z2156⟩,⟨Z2996,Z6676,Z2996,Z2996⟩⟩,⟨⟨(R Z321 u8 8),Z4251,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1342,(R Z5163 u102 102),Z1342,Z1342⟩,⟨(R u45 Z2330 45),(R Z6026 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3233 u64 64),Z7251,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z557,(R Z4655 u112 112),Z557,Z557⟩,⟨(R u29 Z1502 29),Z5326,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),Z6244,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩,⟨⟨Z936,(R (R (R Z4803 u8 8) u72 72) u100 100),Z936,Z936⟩,⟨Z1735,(R Z5466 u100 100),Z1735,Z1735⟩,⟨Z2802,(R Z6516 u92 92),Z2802,Z2802⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1151 24),Z5066,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2199,Z5752,Z2199,Z2199⟩,⟨Z3032,(R Z6807 u92 92),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z447 65),(R Z4334 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5207,Z1380,Z1380⟩,⟨(R u45 Z2385 45),Z6084,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3301 120),Z7495,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4730,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5360 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3545,(R Z7778 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z985,(R (R (R Z4823 u8 8) u60 60) u72 72),Z985,Z985⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨Z2831,(R Z6544 u108 108),Z2831,Z2831⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1946 u40 40),(R Z5611 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2939 113),Z6592,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4048 u8 8) u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1206 24),Z5096,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2253,Z5958,Z2253,Z2253⟩,⟨(R Z3099 u108 108),(R Z6877 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4516 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1424,(R Z5244 u60 60),Z1424,Z1424⟩,⟨(R u49 Z2502 49),Z6152,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3341,(R (R Z7587 u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4771 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5407,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 Z2659 120),(R Z6406 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,(R (R (R Z4867 u8 8) u72 72) u100 100),Z1065,Z1065⟩,⟨(R u45 Z2084 45),(R (R Z5669 u60 60) u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2984,(R (R Z6650 u64 64) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R Z270 u8 8),(R Z4219 u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1311,Z5137,Z1311,Z1311⟩,⟨(R u109 Z2317 109),(R Z6002 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4588 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R Z5305 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),(R Z6208 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3428,(R (R Z7696 u64 64) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z923,(R (R (R Z4789 u8 8) u72 72) u100 100),Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2752,(R Z6445 u64 64),Z2752,Z2752⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3989 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u112 112),Z1114,Z1114⟩,⟨Z2170,(R (R Z5722 u60 60) u102 102),Z2170,Z2170⟩,⟨Z3011,Z6692,Z3011,Z3011⟩⟩,⟨⟨(R u103 Z342 103),(R Z4273 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),(R Z5180 u60 60),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2334 45),Z6038,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,(R Z7264 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4671,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),(R Z5331 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),Z6260,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,(R Z7748 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z959,(R (R (R Z4808 u8 8) u72 72) u112 112),Z959,Z959⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5491 u60 60),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6526 u92 92),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4022 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),Z5072,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2211,(R (R Z5787 u60 60) u100 100),Z2211,Z2211⟩,⟨Z3037,(R Z6817 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z466,Z4361,Z466,Z466⟩,⟨Z1386,(R Z5212 u100 100),Z1386,Z1386⟩,⟨(R u45 Z2398 45),(R Z6099 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3313 u112 112),(R Z7517 u92 92),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z722,(R (R Z4753 u8 8) u72 72),Z722,Z722⟩,⟨Z1553,Z5367,Z1553,Z1553⟩,⟨(R u113 Z2604 113),Z6364,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3555,Z7784,Z3555,Z3555⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4827 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,(R Z5532 u100 100),Z1827,Z1827⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6552,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),(R (R (R Z4833 u8 8) u72 72) u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,(R Z5544 u100 100),Z1838,Z1838⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6566 u64 64),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z4031 u8 8) u72 72) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5082,Z1187,Z1187⟩,⟨Z2232,(R Z5840 u60 60),Z2232,Z2232⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z486 76),Z4414,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6118,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3321,(R Z7530 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4758 u8 8) u72 72) u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),(R Z5380 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3574,(R Z7818 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3852,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4853 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5650 u60 60),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2965,(R Z6600 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z207 1),Z4190,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,(R Z5105 u100 100),Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z5968,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6982 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z510,(R (R Z4556 u100 100) u102 102),Z510,Z510⟩,⟨(R u29 Z1471 29),Z5267,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2510 113),Z6172,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,(R Z7598 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4777 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R Z5422 u102 102),Z1604,Z1604⟩,⟨(R u120 Z2672 120),Z6416,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4874 u8 8) u72 72) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),Z5691,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,Z6658,Z2989,Z2989⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4242 u60 60),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z6012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R (R Z7157 u64 64) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4604 u102 102) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),Z5313,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),Z6218,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R (R Z7714 u92 92) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z928,(R (R (R Z4796 u8 8) u60 60) u72 72),Z928,Z928⟩,⟨Z1712,(R Z5454 u100 100),Z1712,Z1712⟩,⟨Z2769,(R Z6498 u92 92),Z2769,Z2769⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4000 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R (R Z4903 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2185 u108 108),Z5737,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3021 u60 60),(R Z6711 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4292,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1359 u92 92),Z5194,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2339 45),Z6062,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,Z7356,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4699 u60 60) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5343 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),Z6278,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3501,Z7755,Z3501,Z3501⟩⟩,⟨⟨Z970,(R (R Z4814 u8 8) u72 72),Z970,Z970⟩,⟨(R Z1786 u39 39),(R Z5506 u60 60),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6533,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1000 24),(R (R Z4838 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1894 u39 39),Z5570,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2893,(R Z6576 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4039 u8 8) u60 60) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1196 u88 88),Z5088,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2238 u108 108),Z5852,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3048,(R Z6849 u108 108),Z3048,Z3048⟩⟩,⟨⟨Z492,Z4462,Z492,Z492⟩,⟨(R Z1409 u92 92),(R Z5226 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6132,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,(R Z7546 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z776,(R (R (R Z4763 u8 8) u72 72) u112 112),Z776,Z776⟩,⟨(R u29 Z1568 29),(R (R Z5387 u60 60) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,Z6386,Z2628,Z2628⟩,⟨Z3585,(R Z7828 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1038 u88 88),(R (R Z4858 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5656,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2973,(R Z6636 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z227 65),Z4198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5114,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2305 45),Z5980,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7000 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z530,(R Z4568 u100 100),Z530,Z530⟩,⟨(R u29 Z1477 29),(R (R Z5282 u60 60) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z6184,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3390,(R Z7614 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z905,(R (R Z4782 u8 8) u72 72),Z905,Z905⟩,⟨(R (R Z1629 u16 16) u64 64),Z5432,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3978 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z4886 u8 8) u60 60) u72 72),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2150,(R Z5710 u100 100),Z2150,Z2150⟩,⟨Z2993,Z6668,Z2993,Z2993⟩⟩,⟨⟨Z300,Z4247,Z300,Z300⟩,⟨Z1330,(R (R Z5154 u60 60) u100 100),Z1330,Z1330⟩,⟨(R u109 Z2326 109),Z6020,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R (R Z7247 u64 64) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z554,(R Z4619 u102 102),Z554,Z554⟩,⟨(R u93 Z1498 93),(R Z5317 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),Z6238,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R (R Z7729 u64 64) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z932,(R (R Z4800 u8 8) u72 72),Z932,Z932⟩,⟨Z1730,Z5462,Z1730,Z1730⟩,⟨Z2778,(R Z6510 u92 92),Z2778,Z2778⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4008 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),Z5061,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,(R Z5746 u112 112),Z2189,Z2189⟩,⟨Z3029,(R Z6795 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5202,Z1369,Z1369⟩,⟨(R (R Z2381 u102 102) u112 112),Z6078,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨(R u120 Z3295 120),(R Z7369 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z671,(R Z4723 u60 60),Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z5353 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),Z6288,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3517,(R Z7767 u64 64),Z3517,Z3517⟩⟩,⟨⟨Z980,(R (R Z4819 u8 8) u72 72),Z980,Z980⟩,⟨(R u103 Z1808 103),Z5521,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2828,(R Z6541 u108 108),Z2828,Z2828⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z4843 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1941,(R Z5588 u100 100),Z1941,Z1941⟩,⟨(R u113 Z2928 113),Z6584,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4043 u8 8) u72 72),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1200,(R Z5092 u100 100),Z1200,Z1200⟩,⟨Z2243,(R Z5926 u108 108),Z2243,Z2243⟩,⟨Z3079,(R Z6865 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z498 76),(R Z4502 u60 60),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1414,Z5234,Z1414,Z1414⟩,⟨(R u49 Z2490 49),Z6146,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R Z7582 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R Z4768 u8 8) u72 72),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1582 93),Z5401,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2652 u60 60),(R Z6398 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3596,(R Z7847 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R (R (R Z4863 u8 8) u72 72) u100 100) u112 112),Z1042,Z1042⟩,⟨(R u103 Z2022 103),Z5661,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2979,(R Z6643 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z255,(R Z4215 u100 100),Z255,Z255⟩,⟨Z1304,Z5131,Z1304,Z1304⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R (R Z7021 u64 64) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z538,(R Z4583 u100 100),Z538,Z538⟩,⟨(R u93 Z1486 93),(R Z5300 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,Z6198,Z2522,Z2522⟩,⟨Z3418,(R Z7688 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z920,(R (R Z4786 u8 8) u72 72),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5440 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2742,Z6436,Z2742,Z2742⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3984 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z4891 u8 8) u60 60) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2157,(R Z5716 u100 100),Z2157,Z2157⟩,⟨Z2997,Z6680,Z2997,Z2997⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4254,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1343,(R Z5175 u60 60),Z1343,Z1343⟩,⟨(R u45 Z2331 45),(R Z6028 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R Z7256 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z564,(R Z4656 u112 112),Z564,Z564⟩,⟨(R u29 Z1503 29),Z5328,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2554 113),(R Z6250 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z7736,Z3488,Z3488⟩⟩,⟨⟨Z941,(R (R (R Z4804 u8 8) u72 72) u102 102),Z941,Z941⟩,⟨Z1736,(R Z5467 u100 100),Z1736,Z1736⟩,⟨Z2805,(R Z6518 u92 92),Z2805,Z2805⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4013 u8 8) u72 72) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1152 24),Z5067,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2205,(R Z5768 u100 100),Z2205,Z2205⟩,⟨Z3033,(R Z6811 u108 108),Z3033,Z3033⟩⟩,⟨⟨Z455,(R Z4336 u102 102),Z455,Z455⟩,⟨Z1381,Z5208,Z1381,Z1381⟩,⟨(R u45 Z2386 45),Z6086,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3303,Z7496,Z3303,Z3303⟩⟩,⟨⟨(R u80 Z708 80),Z4731,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),Z5361,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),(R Z6358 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3546,(R (R Z7781 u64 64) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z986,(R (R Z4824 u8 8) u72 72),Z986,Z986⟩,⟨Z1821,(R Z5527 u112 112),Z1821,Z1821⟩,⟨(R u103 Z2833 103),Z6546,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1947 u40 40),(R (R Z5614 u60 60) u100 100),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4133,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1212 24),(R Z5099 u60 60),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2263 u60 60),Z5960,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3100 u92 92),(R Z6880 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z502,(R Z4517 u102 102),Z502,Z502⟩,⟨(R Z1435 u60 60),(R Z5249 u102 102),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u49 Z2505 49),Z6154,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,Z7588,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4772 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5416 u60 60),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2661 120),(R Z6408 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4869 u8 8) u72 72) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),(R Z5673 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2985,(R (R Z6651 u64 64) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z281,(R Z4220 u102 102),Z281,Z281⟩,⟨Z1316,(R Z5138 u100 100),Z1316,Z1316⟩,⟨(R u109 Z2318 109),(R Z6004 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3181 u64 64),(R Z7130 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4595 u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),(R Z5306 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),Z6210,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3430,(R (R Z7698 u92 92) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z924,(R (R (R Z4790 u8 8) u72 72) u102 102),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5444 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2754,(R Z6447 u64 64),Z2754,Z2754⟩,Z3665⟩⟩,⟨⟨⟨Z87,(R (R Z3990 u8 8) u72 72),Z87,Z87⟩,⟨Z1120,(R (R (R Z4896 u8 8) u72 72) u112 112),Z1120,Z1120⟩,⟨Z2179,(R Z5724 u102 102),Z2179,Z2179⟩,⟨Z3012,Z6694,Z3012,Z3012⟩⟩,⟨⟨Z343,(R Z4274 u100 100),Z343,Z343⟩,⟨(R Z1355 u92 92),Z5182,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2335 45),Z6046,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3258,(R (R Z7277 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4676 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),Z5333,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R Z6268 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,(R Z7749 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z960,(R (R (R Z4810 u8 8) u60 60) u72 72),Z960,Z960⟩,⟨(R (R Z1761 u100 100) u102 102),Z5492,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2817 120),(R Z6528 u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4024 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z5073,Z1161,Z1161⟩,⟨Z2212,(R (R Z5799 u60 60) u102 102),Z2212,Z2212⟩,⟨Z3038,(R (R Z6832 u92 92) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z476,(R Z4384 u100 100),Z476,Z476⟩,⟨Z1400,(R Z5213 u102 102),Z1400,Z1400⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6100 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3317,(R (R Z7521 u64 64) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z724,(R (R Z4754 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5375 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,(R Z7786 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z991,(R (R (R Z4828 u8 8) u72 72) u100 100),Z991,Z991⟩,⟨Z1828,(R Z5533 u102 102),Z1828,Z1828⟩,⟨(R u120 Z2871 120),Z6554,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R (R (R Z4835 u8 8) u60 60) u72 72),Z997,Z997⟩,⟨(R Z1844 u40 40),(R Z5545 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z6567 u64 64),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z4032 u8 8) u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R Z5085 u60 60),Z1191,Z1191⟩,⟨Z2235,Z5841,Z2235,Z2235⟩,⟨Z3045,(R Z6841 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z488 76),(R Z4430 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,Z5223,Z1406,Z1406⟩,⟨(R u109 Z2424 109),(R Z6126 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3323,(R Z7532 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4759 u8 8) u72 72) u102 102),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),(R Z5381 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),Z6380,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,(R Z7819 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R (R Z4854 u8 8) u72 72) u112 112),Z1031,Z1031⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5652,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2967 u60 60),(R Z6630 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z4194,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1255 29),Z5108,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2299 45),Z5974,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R (R Z6985 u92 92) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z512,(R Z4563 u100 100),Z512,Z512⟩,⟨(R u29 Z1472 29),(R Z5270 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2511 113),Z6178,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,Z7599,Z3375,Z3375⟩⟩,⟨⟨Z883,(R (R Z4778 u8 8) u72 72),Z883,Z883⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u49 Z2682 49),(R Z6422 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R (R (R Z4875 u8 8) u72 72) u102 102),Z1091,Z1091⟩,⟨Z2133,(R Z5695 u60 60),Z2133,Z2133⟩,⟨Z2990,Z6660,Z2990,Z2990⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4243 u60 60),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨(R u109 Z2323 109),Z6014,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7169 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4611 u60 60) u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),Z5314,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),Z6224,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z929,(R (R Z4797 u8 8) u72 72),Z929,Z929⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R u120 Z2771 120),(R Z6500 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4001 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z5057,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2186 u108 108),(R Z5740 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R Z6712 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4306,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z5196,Z1360,Z1360⟩,⟨(R u109 Z2361 109),Z6066,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3291,(R Z7361 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4700 u60 60) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5345,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),Z6280,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3503,(R Z7758 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z971,(R (R Z4815 u8 8) u72 72),Z971,Z971⟩,⟨(R Z1787 u39 39),(R Z5507 u60 60),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2822 120),Z6534,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1001 24),(R (R (R Z4839 u8 8) u72 72) u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5571,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2895 49),Z6578,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4040 u8 8) u60 60) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1197 u88 88),Z5089,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2239 u108 108),(R Z5861 u60 60),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,Z6850,Z3049,Z3049⟩⟩,⟨⟨Z495,(R Z4474 u100 100),Z495,Z495⟩,⟨(R Z1410 u92 92),Z5228,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6134,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3327,(R (R Z7551 u64 64) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z4765 u8 8) u60 60) u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5388 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6388,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3589,(R (R Z7829 u64 64) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1039 u92 92),(R (R (R (R Z4859 u8 8) u72 72) u100 100) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2015 103),Z5657,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2975,(R Z6638 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z232 65),Z4202,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5115,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),(R Z5986 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7002 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,(R (R Z4572 u100 100) u112 112),Z531,Z531⟩,⟨(R u29 Z1483 29),(R Z5283 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2516 113),(R Z6190 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,(R (R Z7617 u64 64) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z906,(R (R Z4783 u8 8) u72 72),Z906,Z906⟩,⟨(R u80 Z1642 80),(R Z5433 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2719 113),Z6430,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3979 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1099 24),(R (R Z4887 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2151,(R Z5711 u100 100),Z2151,Z2151⟩,⟨Z2994,(R Z6672 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z314,Z4248,Z314,Z314⟩,⟨Z1332,(R Z5158 u102 102),Z1332,Z1332⟩,⟨(R u109 Z2328 109),Z6022,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩,⟨⟨Z555,Z4651,Z555,Z555⟩,⟨(R u93 Z1499 93),(R Z5318 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2551 113),Z6240,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R (R Z7731 u64 64) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z933,(R (R Z4801 u8 8) u72 72),Z933,Z933⟩,⟨Z1733,Z5463,Z1733,Z1733⟩,⟨(R Z2785 u102 102),(R Z6512 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4009 u8 8) u72 72) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨Z2197,(R Z5750 u60 60),Z2197,Z2197⟩,⟨Z3030,Z6801,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z441 65),Z4319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z5205 u60 60),Z1370,Z1370⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨Z3297,(R (R Z7382 u64 64) u108 108),Z3297,Z3297⟩⟩,⟨⟨(R Z693 u16 16),(R Z4726 u60 60),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5354 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),(R Z6292 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3519,(R Z7776 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z983,(R (R Z4820 u8 8) u72 72),Z983,Z983⟩,⟨(R u103 Z1809 103),(R Z5522 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2829 103),(R Z6542 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R (R Z4844 u8 8) u72 72) u112 112),Z1005,Z1005⟩,⟨Z1943,(R (R Z5608 u100 100) u102 102),Z1943,Z1943⟩,⟨(R u113 Z2933 113),Z6586,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4046 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1202 24),(R Z5093 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2244,Z5954,Z2244,Z2244⟩,⟨Z3080,(R (R Z6868 u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z499 76),(R Z4503 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1415,(R Z5237 u100 100),Z1415,Z1415⟩,⟨(R u49 Z2493 49),Z6148,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,(R Z7583 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4769 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5405 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6399 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2029 103),Z5662,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2982,(R Z6644 u108 108),Z2982,Z2982⟩⟩,⟨⟨Z264,(R Z4216 u100 100),Z264,Z264⟩,⟨Z1307,(R Z5135 u60 60),Z1307,Z1307⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3175,(R Z7106 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z539 76),(R Z4584 u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),Z5301,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),Z6200,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3424,(R (R Z7690 u92 92) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z921,(R (R Z4787 u8 8) u72 72),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2743,Z6440,Z2743,Z2743⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3986 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),(R (R Z4892 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2158,(R Z5718 u102 102),Z2158,Z2158⟩,⟨Z2998,(R Z6688 u64 64),Z2998,Z2998⟩⟩,⟨⟨Z340,Z4256,Z340,Z340⟩,⟨Z1351,Z5176,Z1351,Z1351⟩,⟨(R u45 Z2332 45),Z6030,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),(R Z7258 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4663 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1504 29),Z5329,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),(R Z6252 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z7737,Z3489,Z3489⟩⟩,⟨⟨Z957,(R (R Z4806 u8 8) u72 72),Z957,Z957⟩,⟨Z1737,(R (R Z5470 u60 60) u100 100),Z1737,Z1737⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6520 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4016 u8 8) u72 72) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1154 24),(R Z5070 u60 60),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2209,(R (R Z5776 u60 60) u100 100),Z2209,Z2209⟩,⟨Z3034,Z6812,Z3034,Z3034⟩⟩,⟨⟨Z459,(R Z4357 u60 60),Z459,Z459⟩,⟨Z1382,Z5209,Z1382,Z1382⟩,⟨(R u45 Z2394 45),Z6094,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3305 120),(R Z7500 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4751 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),Z5362,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2602 113),(R Z6360 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,Z7782,Z3547,Z3547⟩⟩,⟨⟨Z988,(R (R Z4825 u8 8) u72 72),Z988,Z988⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨(R u120 Z2867 120),Z6548,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1009,Z1009⟩,⟨(R Z1950 u40 40),(R Z5615 u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2946,Z6596,Z2946,Z2946⟩⟩,⟨⟨Z194,Z4134,Z194,Z194⟩,⟨(R (R u24 Z1223 24) u56 56),Z5100,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2264 u12 12),Z5962,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6882 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z503,(R Z4543 u60 60),Z503,Z503⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5255 u60 60),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u113 Z2506 113),Z6156,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z7590 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4773 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5417,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2663,Z6410,Z2663,Z2663⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4870 u8 8) u72 72) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),(R Z5678 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2986,(R (R Z6652 u64 64) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z290,Z4227,Z290,Z290⟩,⟨Z1317,(R Z5139 u102 102),Z1317,Z1317⟩,⟨(R u109 Z2319 109),Z6006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3182 u64 64),(R Z7136 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4599 u102 102),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),(R Z5310 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),Z6212,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R Z7699 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z925,(R (R Z4792 u8 8) u72 72),Z925,Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5447,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2757 u56 56),(R Z6448 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z3992 u8 8) u72 72),Z88,Z88⟩,⟨Z1127,(R (R (R Z4897 u8 8) u72 72) u112 112),Z1127,Z1127⟩,⟨Z2182,Z5732,Z2182,Z2182⟩,⟨Z3016,Z6696,Z3016,Z3016⟩⟩,⟨⟨(R u103 Z344 103),(R Z4275 u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1356 u92 92),(R Z5190 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2336 45),Z6050,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3259,(R Z7291 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4683 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),Z5339,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2574,Z6272,Z2574,Z2574⟩,⟨Z3496,(R Z7750 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z967,(R (R Z4811 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1762 u100 100),Z5493,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2818 120),(R (R Z6530 u64 64) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4027 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,Z5076,Z1164,Z1164⟩,⟨Z2215,(R Z5800 u102 102),Z2215,Z2215⟩,⟨Z3041,(R Z6833 u92 92),Z3041,Z3041⟩⟩,⟨⟨Z477,(R Z4386 u102 102),Z477,Z477⟩,⟨Z1401,Z5215,Z1401,Z1401⟩,⟨(R u109 Z2420 109),Z6108,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,Z7522,Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4755 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5376 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,(R Z7790 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z992,(R (R (R Z4829 u8 8) u72 72) u102 102),Z992,Z992⟩,⟨Z1832,Z5535,Z1832,Z1832⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6556,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z998,(R (R Z4836 u8 8) u72 72),Z998,Z998⟩,⟨(R u45 Z1879 45),(R Z5552 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z6568 u64 64),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z139,(R (R (R Z4037 u8 8) u60 60) u72 72),Z139,Z139⟩,⟨Z1193,Z5086,Z1193,Z1193⟩,⟨(R Z2236 u108 108),Z5842,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3046,Z6842,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z489 76),(R Z4458 u60 60),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1407 u92 92),Z5224,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6128 u92 92),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3324,Z7533,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4761 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),(R Z5383 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2617 113),Z6382,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3581,(R (R Z7822 u64 64) u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z4856 u8 8) u60 60) u72 72),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5653 u100 100),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2968 u60 60),(R Z6632 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,Z5109,Z1278,Z1278⟩,⟨(R u45 Z2302 45),Z5976,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6991 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z524,(R Z4564 u100 100),Z524,Z524⟩,⟨(R u29 Z1475 29),(R Z5278 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2512 113),Z6180,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,(R Z7604 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z894,(R (R (R Z4779 u8 8) u72 72) u112 112),Z894,Z894⟩,⟨(R u24 Z1611 24),(R Z5428 u60 60),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2693 49),(R Z6424 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4883 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2136,(R Z5700 u112 112),Z2136,Z2136⟩,⟨Z2991,Z6664,Z2991,Z2991⟩⟩,⟨⟨(R Z298 u102 102),(R Z4244 u60 60),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1328,(R (R Z5148 u100 100) u102 102),Z1328,Z1328⟩,⟨(R u109 Z2324 109),Z6016,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,(R Z7208 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z550,(R Z4615 u102 102),Z550,Z550⟩,⟨(R u93 Z1496 93),Z5315,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z6228,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R (R Z7722 u64 64) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z930,(R (R Z4798 u8 8) u72 72),Z930,Z930⟩,⟨Z1725,Z5458,Z1725,Z1725⟩,⟨(R u120 Z2773 120),(R (R Z6506 u92 92) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4002 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),Z5058,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2187,Z5742,Z2187,Z2187⟩,⟨Z3026,(R Z6747 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,Z5197,Z1363,Z1363⟩,⟨(R u109 Z2362 109),(R Z6074 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3292 120),(R Z7363 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4704 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5349 u60 60),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z6284,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,(R Z7762 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z972,(R (R (R Z4816 u8 8) u72 72) u100 100),Z972,Z972⟩,⟨(R Z1788 u39 39),Z5508,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6535,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1002 24),(R (R (R Z4840 u8 8) u72 72) u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5575,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2921 113),Z6580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4041 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1198 u88 88),Z5090,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2240 u108 108),(R Z5868 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3050,(R Z6855 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z496 76),(R Z4476 u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1411 u92 92),Z5229,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6142 u108 108),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3328,(R Z7556 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4766 u8 8) u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5389 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6392,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3591,(R (R Z7831 u64 64) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z4861 u8 8) u72 72) u100 100),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2016 103),(R Z5658 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2976,(R Z6639 u108 108),Z2976,Z2976⟩⟩,⟨⟨Z244,Z4206,Z244,Z244⟩,⟨(R u93 Z1292 93),Z5126,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2312 45),(R Z5988 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7008 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4579 u60 60) u100 100),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5295 u60 60),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),(R Z6192 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R Z7622 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z907,(R (R Z4784 u8 8) u72 72),Z907,Z907⟩,⟨(R u80 Z1648 80),(R Z5434 u102 102),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2731,Z6432,Z2731,Z2731⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3982 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R (R Z4888 u8 8) u72 72),Z1102,Z1102⟩,⟨Z2152,(R (R Z5714 u60 60) u100 100),Z2152,Z2152⟩,⟨Z2995,Z6674,Z2995,Z2995⟩⟩,⟨⟨Z317,Z4250,Z317,Z317⟩,⟨Z1341,(R (R Z5162 u60 60) u102 102),Z1341,Z1341⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R Z7250 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z556,Z4652,Z556,Z556⟩,⟨(R u29 Z1501 29),Z5320,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),Z6242,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7734 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z934,(R (R Z4802 u8 8) u72 72),Z934,Z934⟩,⟨Z1734,(R (R Z5464 u100 100) u102 102),Z1734,Z1734⟩,⟨Z2787,(R Z6514 u92 92),Z2787,Z2787⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4010 u8 8) u72 72) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1149 24),(R Z5063 u100 100),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2198,(R Z5751 u60 60),Z2198,Z2198⟩,⟨Z3031,(R Z6805 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z446 65),(R Z4333 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5206,Z1376,Z1376⟩,⟨(R u45 Z2383 45),Z6082,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3299 120),(R Z7490 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4727 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1533 93),Z5357,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3531,(R Z7777 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z984,(R (R (R Z4821 u8 8) u72 72) u112 112),Z984,Z984⟩,⟨(R Z1815 u100 100),Z5525,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u103 Z2830 103),(R Z6543 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z4846 u8 8) u60 60) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1945 u40 40),(R Z5610 u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2934 113),Z6588,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4047 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1203 24),Z5095,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2247,Z5956,Z2247,Z2247⟩,⟨Z3083,(R Z6873 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z500 76),Z4507,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1418,(R Z5238 u102 102),Z1418,Z1418⟩,⟨(R u49 Z2497 49),Z6150,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,(R Z7586 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4770 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5406,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6400 u64 64),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2083,(R Z5666 u100 100),Z2083,Z2083⟩,⟨Z2983,(R Z6648 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z267,(R Z4218 u102 102),Z267,Z267⟩,⟨Z1310,Z5136,Z1310,Z1310⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,(R (R Z7121 u92 92) u108 108),Z3176,Z3176⟩⟩,⟨⟨(R u76 Z541 76),(R Z4587 u100 100),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),Z5302,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),(R Z6206 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3427,(R Z7691 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z922,(R (R Z4788 u8 8) u72 72),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2751,Z6444,Z2751,Z2751⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3988 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),(R (R Z4893 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2159,(R Z5719 u102 102),Z2159,Z2159⟩,⟨Z2999,Z6690,Z2999,Z2999⟩⟩,⟨⟨(R u103 Z341 103),Z4266,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5177,Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z6034,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z7259,Z3237,Z3237⟩⟩,⟨⟨(R u76 Z593 76),Z4667,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R Z5330 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),Z6256,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R Z7740 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z958,(R (R Z4807 u8 8) u72 72),Z958,Z958⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5474 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2815 120),(R Z6524 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4021 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1155 24),Z5071,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2210,(R Z5777 u100 100),Z2210,Z2210⟩,⟨Z3035,Z6813,Z3035,Z3035⟩⟩,⟨⟨Z465,(R Z4358 u60 60),Z465,Z465⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨(R u45 Z2395 45),(R Z6098 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u120 Z3308 120),(R Z7516 u92 92),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z715,(R (R Z4752 u8 8) u72 72),Z715,Z715⟩,⟨Z1552,(R Z5363 u100 100),Z1552,Z1552⟩,⟨(R u113 Z2603 113),Z6362,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3550,Z7783,Z3550,Z3550⟩⟩,⟨⟨Z989,(R (R Z4826 u8 8) u72 72),Z989,Z989⟩,⟨Z1826,Z5531,Z1826,Z1826⟩,⟨(R u120 Z2868 120),Z6550,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R (R Z4850 u8 8) u72 72) u102 102),Z1018,Z1018⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5616 u100 100),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2952,(R Z6598 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z195 1),Z4136,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5101,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5964,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6946,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z504,Z4545,Z504,Z504⟩,⟨(R (R Z1438 u12 12) u60 60),Z5256,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u113 Z2508 113),Z6160,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,Z7591,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5418,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2665 120),Z6412,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z4871 u8 8) u72 72) u102 102) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),(R Z5679 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2987,Z6654,Z2987,Z2987⟩⟩,⟨⟨(R Z294 u72 72),Z4231,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,Z5142,Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z6008,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z7144 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4602 u102 102) u112 112),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1492 93),(R Z5311 u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),Z6214,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R (R Z7704 u64 64) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z926,(R (R Z4793 u8 8) u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5451 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2762 120),(R Z6494 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3994 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R (R Z4901 u8 8) u60 60) u72 72),Z1140,Z1140⟩,⟨(R Z2183 u108 108),(R Z5735 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R Z6700 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u103 Z345 103),(R Z4276 u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1357 u92 92),(R Z5191 u60 60),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2337 45),(R Z6058 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3260,(R (R Z7352 u64 64) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4687,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),Z5340,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,Z6274,Z2575,Z2575⟩,⟨Z3498,(R (R Z7753 u64 64) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z968,(R (R Z4812 u8 8) u72 72),Z968,Z968⟩,⟨(R Z1763 u102 102),(R Z5496 u60 60),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6531 u64 64) u92 92),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4028 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z5079 u102 102),Z1167,Z1167⟩,⟨Z2229,(R Z5801 u102 102),Z2229,Z2229⟩,⟨Z3042,(R Z6834 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z478,(R Z4388 u102 102),Z478,Z478⟩,⟨Z1402,Z5216,Z1402,Z1402⟩,⟨(R u109 Z2421 109),Z6114,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R Z7524 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4756 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5377 u100 100) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2613 113),(R Z6374 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R Z7793 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4831 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z5540,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6560,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31036 ok31036)
