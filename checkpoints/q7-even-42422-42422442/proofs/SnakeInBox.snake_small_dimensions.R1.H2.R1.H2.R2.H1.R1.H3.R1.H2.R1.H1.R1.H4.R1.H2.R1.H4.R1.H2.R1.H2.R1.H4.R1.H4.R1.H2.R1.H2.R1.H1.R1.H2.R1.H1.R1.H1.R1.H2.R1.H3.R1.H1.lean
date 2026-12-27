import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24555 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 94567664025616) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 1130511268005314572) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 6789140487533087719438) (lf 130305886822541) (lf 130305886822541)) (lf 139104127639725)) (node (node (lf 42334217805837) (lf 100066832859176) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191824) (lf 738675561106538518) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 134704738771141) (lf 1153056754604359702) (lf 134704738771141) (lf 134704738771141)) (lf 8389566517)) (node (node (lf 12013707411) (lf 6346436651858344083484) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 107762541953072) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 936856480001851440) (lf 1827027) (lf 1827027)) (lf 3260675)) (node (node (lf 4362330129) (lf 123156577386536) (lf 4362330129) (lf 4362330129)) (node (lf 12819292335) (lf 140754334302278) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 9003056061838852423768) (lf 7047258181) (lf 7047258181)) (lf 3473723))) (node (node (node (lf 4630814725) (lf 6198817656675055681552) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 140754333827084) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 7674737325460087685134) (lf 6510223437) (lf 6510223437)) (lf 7584210991)) (node (node (lf 95118293049477) (lf 100067235512366) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 1071941933532561430) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 140748494602276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805189939383)) (node (node (lf 810733704834072708) (lf 131951865233436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 138005219033136) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 1108015258624950320) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 99517413531813) (lf 7084369473998944649260) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1062968269717995608) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3359055))) (node (node (node (lf 4764917767) (lf 7895990169053459496976) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 1130517865209397262) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353741) (lf 936830091722620948) (lf 132506252353741) (lf 132506252353741)) (lf 62129722695729)) (node (node (lf 96216999387275) (lf 112162400469046) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 1130522264732368932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 9076689887159191650340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7047159865)) (node (node (lf 118209782210711) (lf 9297978755151535980574) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 1130537659237564472) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 9076770962947600744504) (lf 6510338135) (lf 6510338135)) (lf 3260709)) (node (node (lf 10847144912193109417990) (lf 8855256909476329340980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7047094343) (lf 1130538762238869612) (lf 7047094343) (lf 7047094343)) (lf 16040911015) (lf 3408225))) (node (node (node (lf 92368641507460) (lf 131951865233436) (lf 92368641507460) (lf 92368641507460)) (node (lf 26941189333009) (lf 85222083657748) (lf 26941189333009) (lf 26941189333009)) (node (lf 1089988771796639890) (lf 8707601875600417259542) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 141303419347153)) (node (node (lf 3288473615) (lf 117661971955796) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669491) (lf 1130512369261789222) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034163412) (lf 972868784883105830) (lf 15034163412) (lf 15034163412)) (lf 9445872513900345000124)) (node (node (lf 846763051944411276) (lf 94569274638376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980123837) (lf 1098986071620747332) (lf 16980123837) (lf 16980123837)) (node (lf 141302345441489) (lf 9076734941847163109446) (lf 141302345441489) (lf 141302345441489)) (lf 3178801)) (node (node (lf 57728185999399) (lf 131955623329876) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 891789696731316236) (lf 59928820162573) (lf 59928820162573)) (lf 131957033566376) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 105562780467216) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 1130517865075179532) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 7969732108252646506510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091565)) (node (node (lf 86321394720907) (lf 138549740404776) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 1130504671606538262) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 7969741127546529169444) (lf 134704470204565) (lf 134704470204565)) (lf 134706483601589)) (node (node (lf 7748434236364146507923) (lf 6420241642551826022428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 114359611818032) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 1071965570347876400) (lf 1728715) (lf 1728715)) (lf 3514795)) (node (node (lf 6509797393) (lf 7527055302971760164908) (lf 6509797393) (lf 6509797393)) (node (lf 4362543153) (lf 1130531063778312272) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 1153055659521900632) (lf 7852564549) (lf 7852564549)) (lf 3408193))) (node (node (node (lf 1613957) (lf 6420223621556246741008) (lf 1613957) (lf 1613957)) (node (lf 1062952877763674276) (lf 747682759824424974) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 925777) (lf 8560226076996030562318) (lf 925777) (lf 925777)) (lf 131957436268774)) (node (node (lf 6346382602072256233604) (lf 117659421818926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 747687708499165220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 8560118002699601379364) (lf 135804653084887) (lf 135804653084887)) (lf 1112522164304265398)) (node (node (lf 954862087519248516) (lf 7084306415907579953182) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548467) (lf 1130511270958104632) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 140753461166128) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 125906229436549) (lf 7822338316140471222316) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358017388676) (lf 1130538760896692312) (lf 125358017388676) (lf 125358017388676)) (lf 7047274567) (lf 3539279))) (node (node (node (lf 1368199) (lf 8265006115321614434320) (lf 1368199) (lf 1368199)) (node (lf 131404458746023) (lf 1130531059349127182) (lf 131404458746023) (lf 131404458746023)) (node (lf 131956429430988) (lf 9076734914359372414996) (lf 131956429430988) (lf 131956429430988)) (lf 13577312605488510992432)) (node (node (lf 96217938911371) (lf 138550679928886) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 1130533259848810532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 8707800041680603316260) (lf 5973401685) (lf 5973401685)) (lf 1693417238545760312)) (node (node (lf 963870386419851410) (lf 123155906297886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 891820488761327684) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 9076897063737167347768) (lf 6376054815) (lf 6376054815)) (lf 3227943)) (node (node (lf 127004935774343) (lf 123157382692916) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047159877) (lf 1130538762373087342) (lf 7047159877) (lf 7047159877)) (lf 9076870068535266164902) (lf 3162467))) (node (node (node (lf 1138699) (lf 94568603549726) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 1130511268542185492) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 1107967979624464406) (lf 64327135043605) (lf 64327135043605)) (lf 1153054011731837136)) (node (node (lf 5435957261) (lf 1736788) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 1130522264866586662) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 8560226090190170095654) (lf 761883) (lf 761883)) (lf 141304224686273)) (node (node (lf 8117414155484147122316) (lf 7895990182247599030312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 936857584546742342) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 9076843028238220197958) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309873)) (node (node (lf 101716168335525) (lf 138553498501216) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 7305739392490930634764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726059) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1130531059214909452) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436399631) (lf 9076536752677232869390) (lf 5436399631) (lf 5436399631)) (lf 139104127393965)) (node (node (lf 112710479093899) (lf 105564659515436) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 1130512368188047382) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 882795691481890852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041812513980628)) (node (node (lf 10182981059645083369476) (lf 95667980976156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719529) (lf 127553751547952) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1071971067906097200) (lf 1663131) (lf 1663131)) (lf 3195149)) (node (node (lf 1297089471254331408) (lf 9297942734051098345516) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 1153027620231151800) (lf 1130534362313244752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 9076897090125446414440) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 6420241635954756255760) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 828747553117241358) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 9076861011850404134926) (lf 7583965201) (lf 7583965201)) (lf 131957436235950)) (node (node (lf 7527046286980775231620) (lf 105565196386356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 1130504672546062372) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 7969876235535350530084) (lf 135804250415255) (lf 135804250415255)) (lf 7986913369)) (node (node (lf 10256777031044682629126) (lf 6420241643651337650206) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 1130517868027969592) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 9076689898154307928120) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 1026919682362613892) (lf 9298113870836938735660) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14362927238) (lf 1071984265065775208) (lf 14362927238) (lf 14362927238)) (lf 7986798631) (lf 3424599))) (node (node (node (lf 13355835527) (lf 94568469331996) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1130534357884059662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 6125057705276382412822) (lf 1728595) (lf 1728595)) (lf 132507192107241)) (node (node (lf 783705509597364358) (lf 123158187999296) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508503) (lf 140754334023716) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 1153035864822644772) (lf 6510288981) (lf 6510288981)) (lf 2056427)) (node (node (lf 253979) (lf 6641602578033813061672) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 972885282054144068) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 7969930296323065118788) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 1035923583082487942) (lf 9298077847537477845046) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15772262603) (lf 140754334695542) (lf 15772262603) (lf 15772262603)) (lf 860201) (lf 3244397))) (node (node (node (lf 13624254603) (lf 112160789856286) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605713) (lf 972862741596012564) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400518164) (lf 8560181045397803286550) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577896691)) (node (node (lf 9731956877) (lf 131956428636256) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 1130533259983028262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 9076861025044543668262) (lf 1007691) (lf 1007691)) (lf 141304157569216)) (node (node (lf 855771350710796430) (lf 8264952085320225423400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 1044943975603830854) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 8707908152260916215888) (lf 1892581) (lf 1892581)) (lf 3408183)) (node (node (lf 15637749927) (lf 1130484879725854732) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 7969930265536739541004) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930637) (lf 3416479)))) (node (node (node (node (lf 2483134469) (lf 6346382602065745772560) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 1130534357749841932) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588385046542) (lf 1071934784022118414) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 9298240007368015970476)) (node (node (lf 112709673787525) (lf 123156845821996) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 1044920335768289302) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1044925280483147812) (lf 65426915254343) (lf 65426915254343)) (lf 1135041811574325428)) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897448) (lf 138004547862576) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389402717) (lf 1108004263508508720) (lf 8389402717) (lf 8389402717)) (lf 3293455)) (node (node (lf 29140078370853) (lf 7822230229749414133804) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 140751448268880) (lf 140750441906360) (lf 140750441906360)) (lf 15906676933) (lf 3391821))) (node (node (node (lf 1543626759) (lf 7527046280379342618640) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 1130511268139532302) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 7305649324896429572116) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946225)) (node (node (lf 3154255887) (lf 131953475846196) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025317) (lf 1130512369127571492) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8560181053094384680996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986683961)) (node (node (lf 118208171532435) (lf 8855220868584682405918) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 1062950677531951160) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1153035866164822072) (lf 14832738461) (lf 14832738461)) (lf 3277089)) (node (node (lf 10846928735012546469894) (lf 131952938975276) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5436399685) (lf 140754334580840) (lf 5436399685) (lf 5436399685)) (lf 15638257863) (lf 3473755))) (node (node (node (lf 11342585991) (lf 105563585773596) (lf 11342585991) (lf 11342585991)) (node (lf 35737416622125) (lf 738675560972320788) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 7305649325995941199894) (lf 14295916691) (lf 14295916691)) (lf 132507192074449)) (node (node (lf 1187857) (lf 116561923440716) (lf 1187857) (lf 1187857)) (node (lf 93696104703966975552176150) (lf 1130504672680280102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687700) (lf 9076843009546522525732) (lf 123159866687700) (lf 123159866687700)) (lf 14020088513050675216444)) (node (node (lf 1269899) (lf 7822194198753371848744) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1062957274601717828) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 8781695121958818873412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359023)) (node (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 7305649320498383061004) (lf 44535388921925) (lf 44535388921925)) (lf 1080992019110461608) (lf 3408241))) (node (node (node (lf 1155085) (lf 138549069316126) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 1062934734143586324) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319301) (lf 9076770944255903072278) (lf 134704470319301) (lf 134704470319301)) (lf 9224480056519836713138)) (node (node (lf 114358941237388) (lf 2064508) (lf 114358941237388) (lf 114358941237388)) (node (lf 1515577) (lf 1130538757541249062) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 936849882931986480) (lf 1810643) (lf 1810643)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 7896026211044618059816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1071965573368102982) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 8781713142954398154832) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 15637881001) (lf 747682759690207244) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 6051207674188580175886) (lf 114912724033677) (lf 114912724033677)) (lf 110016382146554406048989228) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 95667175669776) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 891797947766325260) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 7231862345302922264590) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823949)) (node (node (lf 80999653353768227677749252) (lf 112161460944936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491159056) (lf 747682760361295894) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 747687701318516772) (lf 119311307415701) (lf 119311307415701)) (lf 7852433461)) (node (node (lf 14161191059) (lf 6420223628153316507676) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 138001863180336) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1062957271447273520) (lf 1827019) (lf 1827019)) (lf 3416479)) (node (node (lf 6509813777) (lf 131952670539816) (lf 6509813777) (lf 6509813777)) (node (lf 12819292319) (lf 972891879123910736) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 9076843038133824847960) (lf 7047258149) (lf 7047258149)) (lf 3506491))) (node (node (node (lf 1155205) (lf 6420178585559972954128) (lf 1155205) (lf 1155205)) (node (lf 130303739125901) (lf 698140415144149006) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965261) (lf 7969885230639977381902) (lf 7583965261) (lf 7583965261)) (lf 7449960495)) (node (node (lf 112710479093893) (lf 105564793733166) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 1130534358420930582) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 7305739405685070168100) (lf 135804250415315) (lf 135804250415315)) (lf 135805928259798)) (node (node (lf 954848892909928580) (lf 138548935098396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 417835) (lf 17181138992) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 140753326932016) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 95119098552453) (lf 100067101294636) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 1130533263338471512) (lf 117111747289221) (lf 117111747289221)) (lf 1892455) (lf 3408207))) (node (node (node (lf 4765048839) (lf 8855220860888101011472) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 972862741193359374) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556881) (lf 1044916484390125588) (lf 123709085556881) (lf 123709085556881)) (lf 62129722499121)) (node (node (lf 87420906365063) (lf 117659958689846) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 1044925283906158628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1153030367264423972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693418338862825528)) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 1130538758749208632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 9003056044246666379320) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 100617059377319) (lf 8265096207105371308084) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159879) (lf 140754334613612) (lf 7047159879) (lf 7047159879)) (lf 16577781959) (lf 3473761))) (node (node (node (lf 11275387012) (lf 138548935098396) (lf 11275387012) (lf 11275387012)) (node (lf 62125695688745) (lf 137998641790996) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 9002749780780306956310) (lf 1744981) (lf 1744981)) (lf 141303419314385)) (node (node (lf 5435957263) (lf 123159530176596) (lf 5435957263) (lf 5435957263)) (node (lf 135802505339063) (lf 936839992360697894) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 1107976775717486630) (lf 778333) (lf 778333)) (lf 9445872513899808129212)) (node (node (lf 990878240020267148) (lf 6715398561528040243240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 1130537660042870852) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714764496) (lf 8560262136579375169606) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)) (node (node (lf 31339370061861) (lf 138552693194836) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551661581) (lf 972854491231944716) (lf 59928551661581) (lf 59928551661581)) (lf 7449976939) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 112159850332176) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438154) (lf 972862741059141644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854107422429315212) (lf 8560027918612425900046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057627309)) (node (node (lf 95117487743115) (lf 1376296) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 882790749182656534) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 8560036937906308562980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664461525)) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617616424) (lf 138002668585008) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 972891874627551280) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 6510092317) (lf 7895990184446622285868) (lf 6510092317) (lf 6510092317)) (node (lf 11806208975238779568176) (lf 1062963871671484496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 1153056759033544792) (lf 7852564517) (lf 7852564517)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 6715371526736136437776) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 1130494775464869902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 663569) (lf 8560262105793049591822) (lf 663569) (lf 663569)) (lf 1080995317913796782)) (node (node (lf 7526974222789667537028) (lf 131953073193006) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 1130494776941264932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 9002839860469435924516) (lf 122610110881943) (lf 122610110881943)) (lf 135805122822326)) (node (node (lf 1237015) (lf 7895963155152276619294) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 891813891691561016) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 7674728341350577111096) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 810742502202318980) (lf 8855355984270085161004) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125358554259588) (lf 140754334449752) (lf 125358554259588) (lf 125358554259588)) (lf 7047274535) (lf 3391829))) (node (node (node (lf 1630343) (lf 8855301925681393827856) (lf 1630343) (lf 1630343)) (node (lf 131403384938639) (lf 1062934733740933134) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757008) (lf 9003056024455457079316) (lf 131955422757008) (lf 131955422757008)) (lf 13577312605488510795824)) (node (node (lf 96217938911367) (lf 1490998) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 1130534359360454692) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 8781587017975575740452) (lf 6510288983) (lf 6510288983)) (lf 1024123)) (node (node (lf 963870385950048390) (lf 131951999451166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 1130512371275055172) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 1153055657374416952) (lf 778271) (lf 778271)) (lf 3260711)) (node (node (lf 100617059360903) (lf 131953475846196) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159889) (lf 140754334629998) (lf 7047159889) (lf 7047159889)) (lf 1908841) (lf 3309923))) (node (node (node (lf 1006739467) (lf 95668115193886) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605737) (lf 891797948303196180) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 9076680872263355498518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011731804368)) (node (node (lf 44533509398541) (lf 123159664394326) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968320663) (lf 1044926383417786406) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 8560262118987189125158) (lf 778315) (lf 778315)) (lf 141304224555201)) (node (node (lf 1302559) (lf 6715425583125804515368) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 1130517868967493702) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214430691536) (lf 9076861042636729712710) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391797)) (node (node (lf 11342766245) (lf 138554572243056) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082885) (lf 8560117989505461846028) (lf 114912724082885) (lf 114912724082885)) (lf 16040943819) (lf 3219847)))) (node (node (node (node (lf 80273610948740) (lf 138548129792016) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941055082509) (lf 1062934733606715404) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747471) (lf 1153012773601722382) (lf 7449747471) (lf 7449747471)) (lf 9298240007368016167116)) (node (node (lf 112711552835723) (lf 112161729380396) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 936833944711200790) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 891802890870849572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041812513980596)) (node (node (lf 99516339626131) (lf 9297969746852769595420) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288703145) (lf 138004279394352) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 1098992666072973360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244301)) (node (node (lf 1297089473536049168) (lf 95669054717996) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1153027620231151800) (lf 1130537660848177232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 9076870070726705397868) (lf 15638241477) (lf 15638241477)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 6641602564839673528336) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 1130504671069667342) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223437) (lf 1153052356020912142) (lf 6510223437) (lf 6510223437)) (lf 131407344877742)) (node (node (lf 7527046286980976582788) (lf 112162266251316) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 882795697320525860) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 8560172045895129923620) (lf 118211661586583) (lf 118211661586583)) (lf 7986913337)) (node (node (lf 10256777044238822162438) (lf 6715389548831227346974) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 1130522266074546232) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1153030368606601272) (lf 16980353237) (lf 16980353237)) (lf 3178785)) (node (node (lf 1026919682631049348) (lf 116559775957036) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15436669062) (lf 1130534363923857512) (lf 15436669062) (lf 15436669062)) (lf 6912794663) (lf 3490135))) (node (node (node (lf 11208417415) (lf 95667980976156) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1130538755930636302) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 738672805482364950) (lf 5839167571) (lf 5839167571)) (lf 141303419363565)) (node (node (lf 783713206245908618) (lf 131954281152576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 91269867372582) (lf 65424633159703) (lf 65424633159703)) (node (lf 729173) (lf 8560262117887677497380) (lf 729173) (lf 729173)) (lf 2072701)) (node (node (lf 1286299) (lf 6715389554328785485864) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 1130522266879852612) (lf 8389107765) (lf 8389107765)) (node (lf 123160269340830) (lf 8781587035567761784900) (lf 123160269340830) (lf 123160269340830)) (lf 3440941)) (node (node (lf 1035927981128999046) (lf 117659958689846) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13758980235) (lf 9076464693983683182604) (lf 13758980235) (lf 13758980235)) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 11476787339) (lf 117658348077086) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 1130522263658627092) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 7969930271034297679894) (lf 119311307530437) (lf 119311307530437)) (lf 16443662547)) (node (node (lf 114908697059469) (lf 1835104) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076626847213796245654) (lf 1071947981182058534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 1153052357631524902) (lf 614427) (lf 614427)) (lf 141304157438144)) (node (node (lf 999886538786652302) (lf 9297969753449839362088) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 1130531063107223622) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 8781695128555888640080) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 12416524453) (lf 1130485979237498892) (lf 12416524453) (lf 12416524453)) (node (lf 130305886871693) (lf 8560226075896518934540) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930605) (lf 3441021)))) (node (node (node (node (lf 4630618117) (lf 6420169578360718196752) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 1098963530625744908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879407054862) (lf 1107963581577953294) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 131952938975276) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638579237) (lf 1130531059885998102) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 1062939679261065252) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 117108525670533) (lf 9298167905236374257692) (lf 117108525670533) (lf 117108525670533)) (node (lf 499755) (lf 130852286480432) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 1071984262045827120) (lf 6510321693) (lf 6510321693)) (lf 3457297)) (node (node (lf 10773348927599370633253) (lf 8855247897879028072492) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1613893) (lf 140754334384208) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3440973))) (node (node (node (lf 2617368583) (lf 8855211853688846254096) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 891797947900542990) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 7674584206371291693076) (lf 62127843418129) (lf 62127843418129)) (lf 62129856913489)) (node (node (lf 3154370575) (lf 138550545711156) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 936838892849070116) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 8707755005684329529380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852597337)) (node (node (lf 118209782145171) (lf 95668115193886) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 1130533261190987832) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 8560262128882793775160) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 10847144912193109426215) (lf 138550008840236) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5973270597) (lf 1071986464089030764) (lf 5973270597) (lf 5973270597)) (lf 15638257831) (lf 3490139))) (node (node (node (lf 11342585989) (lf 112160655638556) (lf 11342585989) (lf 11342585989)) (node (lf 26941189365777) (lf 1130493676355878932) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 7674584207470803320854) (lf 16309215443) (lf 16309215443)) (lf 141303419363537)) (node (node (lf 1140973581) (lf 131955086458956) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 882796796832153638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 1153049058962374692) (lf 123159866687700) (lf 123159866687700)) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 7895981175048344272936) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1130533261996294212) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179345) (lf 9076843027138708570180) (lf 123710025179345) (lf 123710025179345)) (lf 3408175)) (node (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 7674584201973245181964) (lf 59928551710789) (lf 59928551710789)) (lf 1080992019110461608) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 1294366) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446929) (lf 1098963531162615828) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510599237829) (lf 9076843001849941131286) (lf 121510599237829) (lf 121510599237829)) (lf 2007157)) (node (node (lf 1204243) (lf 6198817663272125448220) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 140754334040102) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 972878680487821360) (lf 1810635) (lf 1810635)) (lf 3187075)) (node (node (lf 2080612369) (lf 8264961092519480180776) (lf 2080612369) (lf 2080612369)) (node (lf 12953575607) (lf 1130534361642156102) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 9003074071839315427408) (lf 1990891) (lf 1990891)) (lf 3277113)) (node (node (lf 1044936279962468516) (lf 85221546786828) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323533) (lf 675618012652552206) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091627) (lf 3383707))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98965710602256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772000427) (lf 1130512367516958732) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 7305649321597894688782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823917)) (node (node (lf 81000834017446539126980612) (lf 117659019165736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645356941328) (lf 85222217875478) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704738771093) (lf 7305658340891777351716) (lf 134704738771093) (lf 134704738771093)) (lf 68727329169461)) (node (node (lf 12013723795) (lf 6715371533333206204444) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 108862053597232) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 936857579513495600) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 6510092319) (lf 138549740404776) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 1130522267685158992) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 9076861052532334362712) (lf 7315693637) (lf 7315693637)) (lf 3522875))) (node (node (node (lf 1220741) (lf 7084261372214724771856) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 1130485979371716622) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 8560181040999756775438) (lf 5436448785) (lf 5436448785)) (lf 132507192090799)) (node (node (lf 112711552835717) (lf 112161863598126) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 1130537656955863062) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 7674674287159932289060) (lf 119311441748119) (lf 119311441748119)) (lf 135805928259766)) (node (node (lf 954862087519248530) (lf 6420223629252828135454) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558540946620442) (lf 17181925424) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 1099009158747635760) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 99517413499013) (lf 7527136367765052981292) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554316997) (lf 1130534362850115672) (lf 125358554316997) (lf 125358554316997)) (lf 7449944167) (lf 3457359))) (node (node (node (lf 1171591) (lf 95667175669776) (lf 1171591) (lf 1171591)) (node (lf 131403384971407) (lf 1130522263255973902) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579089) (lf 1098959680723877908) (lf 132505178579089) (lf 132505178579089)) (lf 62129454063665)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 1130531060825522212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7969930278730879074340) (lf 1777753) (lf 1777753)) (lf 1693418338862694456)) (node (node (lf 819742003734659206) (lf 105563719991326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 140749837656120) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 9076843020541638803512) (lf 6510338079) (lf 6510338079)) (lf 3162407)) (node (node (lf 96218610196615) (lf 116560312827956) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973352517) (lf 1130537662861443182) (lf 5973352517) (lf 5973352517)) (lf 16577781927) (lf 3490145))) (node (node (node (lf 11275468934) (lf 1277980) (lf 11275468934) (lf 11275468934)) (node (lf 35737416622097) (lf 1130504671472320532) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 9076536757075279380502) (lf 64327403610181) (lf 64327403610181)) (lf 1153054011731837160)) (node (node (lf 44533509398543) (lf 131955623329876) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107859607) (lf 1130517866820010022) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 140748628820006) (lf 761939) (lf 761939)) (lf 9335178535360133824700)) (node (node (lf 990895282651873428) (lf 7084333443002902364200) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 1130538759554515012) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 8707908146763358076998) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244337)) (node (node (lf 57727649128485) (lf 138552827412566) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 1044912086343614476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 117657408552976) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1130522263121756172) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8781388847497343172622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590573)) (node (node (lf 112709673787531) (lf 95669054717996) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 1130511268676403222) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 1153012775078117412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664330421)) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 118757658394672) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1044949469739221040) (lf 1728667) (lf 1728667)) (lf 3383707)) (node (node (lf 6510092305) (lf 8264925065921484406828) (lf 6510092305) (lf 6510092305)) (node (lf 141300197728441) (lf 1130533262801600592) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 8781713156148537688168) (lf 6778560549) (lf 6778560549)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 7084306408210998558736) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 85221681004558) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096337) (lf 9076770939857856561166) (lf 7584096337) (lf 7584096337)) (lf 1080995317913796782)) (node (node (lf 7527046280383705464964) (lf 1425454) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 90170355744804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 7305793448880598712356) (lf 135804250415303) (lf 135804250415303)) (lf 1112522164304265398)) (node (node (lf 47832447049751) (lf 8855193846986918133790) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 1130512370469748792) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 1153029269094957112) (lf 16980386013) (lf 16980386013)) (lf 3440927)) (node (node (lf 1026919682631073957) (lf 9298077842039919706156) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 712775) (lf 1062977065811017832) (lf 712775) (lf 712775)) (lf 7986864231) (lf 3424597))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 1130533258372415502) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1080987069898653840) (lf 9076861015148939018260) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 13577312605488242360368)) (node (node (lf 6420178585566483398790) (lf 112163071557696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 1130537657895387172) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 9002947946860493013028) (lf 6510288983) (lf 6510288983)) (lf 2072827)) (node (node (lf 963870386419851398) (lf 138549069316126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389140541) (lf 936856485035114564) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1153056756886061112) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477237858288402502) (lf 1130538762775740532) (lf 1477237858288402502) (lf 1477237858288402502)) (lf 925801) (lf 3178861))) (node (node (node (lf 9597722763) (lf 98966650126366) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 1130512368053829652) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 7674737329858134196246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011597586640)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 1130531060959739942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 9076770953051996094502) (lf 778267) (lf 778267)) (lf 141303419248833)) (node (node (lf 2080563215) (lf 7084360464600666636328) (lf 2080563215) (lf 2080563215)) (node (lf 16980091037) (lf 972886381565771846) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 9076897071433748742214) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 12416524455) (lf 698136016963354636) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 7674728317161321299980) (lf 114912724082829) (lf 114912724082829)) (lf 15772246187) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 1179664) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 1130533258238197772) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449665551) (lf 936826793187737614) (lf 7449665551) (lf 7449665551)) (lf 9298240007368016167084)) (node (node (lf 86321394720901) (lf 116559775957036) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308920467) (lf 1130517865746268182) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 936838887815643172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1135041812513849524)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532897460) (lf 129749620228123) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 1044953867785797680) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 1297089473536032784) (lf 7084360466799689891884) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 140750441922748) (lf 1107999867945271376) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 9076897092324469669996) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 6715389541134645952528) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 882790748645785614) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965261) (lf 6051207677487115059220) (lf 7583965261) (lf 7583965261)) (lf 1974385)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1130511269615927332) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 7674737337554715590692) (lf 135804116164759) (lf 135804116164759)) (lf 7986815065)) (node (node (lf 84023517546408279781031942) (lf 8264916051025648255006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564827) (lf 1044936279022436408) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 8560226100085774745656) (lf 14832803997) (lf 14832803997)) (lf 3211553)) (node (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 1130537662458789992) (lf 126458200121478) (lf 126458200121478)) (lf 16040927463) (lf 3359067))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 140747891392526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 6789140491931134230550) (lf 14430150867) (lf 14430150867)) (lf 132507192107217)) (node (node (lf 783713206245908614) (lf 138551351017536) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93694038668630720082395158) (lf 137999849750566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794713) (lf 9002983975657512042532) (lf 794713) (lf 794713)) (lf 14020088513050675347548)) (node (node (lf 1302683) (lf 7084324435803647606824) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1044942876092203076) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 9002947964452679057476) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128656552321162) (lf 675616913140924428) (lf 128656552321162) (lf 128656552321162)) (lf 132506789388457) (lf 3285391))) (node (node (node (lf 13624270987) (lf 123155906297886) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 1044920335634071572) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771155) (lf 8560226081394077073430) (lf 134704738771155) (lf 134704738771155)) (lf 16577880275)) (node (node (lf 14026940559) (lf 138554572243056) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 1130534359494672422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 882806686598234160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157563658807279808)) (node (node (lf 999903581552459926) (lf 98967321215016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 1062958374113345606) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 9003056057440805912656) (lf 1990885) (lf 1990885)) (lf 3506487)) (node (node (lf 128105521160357) (lf 738675560435449868) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510062301381) (lf 9076861010750892507148) (lf 121510062301381) (lf 121510062301381)) (lf 62129722466349) (lf 3473789)))) (node (node (node (node (lf 2483200005) (lf 7084252365015470014480) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 1130537656284774412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 140747018207246) (lf 1712209) (lf 1712209)) (lf 9298240007367613317292)) (node (node (lf 112710479126669) (lf 138550008840236) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 1062934734277804054) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 1098968476816900132) (lf 65426915254295) (lf 65426915254295)) (lf 7986667575)) (node (node (lf 117110136348821) (lf 123155772080156) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 138004682096688) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1099005860212703280) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 10773348923201055662084) (lf 9297969755648862617644) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5704884293) (lf 1044953871208480856) (lf 5704884293) (lf 5704884293)) (lf 16443547845) (lf 3457357))) (node (node (node (lf 4764852231) (lf 7084333429808762830864) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 1130512367651176462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7584096337) (lf 828743699055116308) (lf 7584096337) (lf 7584096337)) (lf 62129856913457)) (node (node (lf 81604190059559036492267526) (lf 1474612) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 1130517866685792292) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 8781541981979301953572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852597305)) (node (node (lf 100615985488007) (lf 7084369466302363254814) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 1071957876786708536) (lf 2056371) (lf 2056371)) (node (lf 9298167940976408625308) (lf 8781623057767711047736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195173)) (node (node (lf 10847144907794660253702) (lf 7084369475098456277038) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047012421) (lf 1130534364192292972) (lf 7047012421) (lf 7047012421)) (lf 16577847527) (lf 3318163))) (node (node (node (lf 92368641507460) (lf 117658213859356) (lf 92368641507460) (lf 92368641507460)) (node (lf 62125695688749) (lf 747682760227078164) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 7969732112650693017622) (lf 14430134419) (lf 14430134419)) (lf 141303419347177)) (node (node (lf 26939175854093) (lf 138552156323916) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 1130511269750145062) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564376788) (lf 9076861023945032040484) (lf 14564376788) (lf 14564376788)) (lf 114852565098911132447113276)) (node (node (lf 1946329101) (lf 8264916056523206393896) (lf 1946329101) (lf 1946329101)) (node (lf 12953559213) (lf 1071964473856475204) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 9076861041537218084932) (lf 141302345490649) (lf 141302345490649)) (lf 3457327)) (node (node (lf 31339370061863) (lf 9298167936022699835476) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 828739301008605196) (lf 59928820162629) (lf 59928820162629)) (lf 128108541542568) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 94569274638376) (lf 42333143965709) (lf 42333143965709)) (node (lf 91882494649641645491191848) (lf 1130537656821645332) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134705007239381) (lf 9076861016248450646038) (lf 134705007239381) (lf 134705007239381)) (lf 8389566579)) (node (node (lf 1543675923) (lf 7084261378811794538524) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 101165472088112) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 1044936275599491120) (lf 2056413) (lf 2056413)) (lf 3195139)) (node (node (lf 4362330141) (lf 116559507521576) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 1130537660177088582) (lf 12953575599) (lf 12953575599)) (node (lf 133056612319460) (lf 9076861048134287851600) (lf 133056612319460) (lf 133056612319460)) (lf 3359035)) (node (node (lf 1400875) (lf 137998104920076) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 6125057700878335901710) (lf 130306960629957) (lf 130306960629957)) (lf 132507057873101) (lf 85771570872336))))) (node (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 936833944040112140) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 7674584203072756809742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091597)) (node (node (lf 81000834017453136398098436) (lf 131952670539816) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 137998776008726) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 7674593222366639472676) (lf 134705007206597) (lf 134705007206597)) (lf 139104664576213)) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 138001997414448) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 1062958370958917680) (lf 1826971) (lf 1826971)) (lf 3482023)) (node (node (lf 4362313745) (lf 7084333445201925619756) (lf 4362313745) (lf 4362313745)) (node (lf 1581121) (lf 1044949473161969744) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9076897081329353392216) (lf 7315693605) (lf 7315693605)) (lf 3375425))) (node (node (node (lf 1351813) (lf 6346436645261274316816) (lf 1351813) (lf 1351813)) (node (lf 846771849111306380) (lf 738675560569667598) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794705) (lf 7969930266636251168782) (lf 794705) (lf 794705)) (lf 132507192058031)) (node (node (lf 112711552966797) (lf 116559910174766) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 140754333909014) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 7969822192339821985828) (lf 122610110881991) (lf 122610110881991)) (lf 135805928128694)) (node (node (lf 954862087049461892) (lf 6715371534432717832222) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 882806692436803640) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1108016358136594480) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 125906229502117) (lf 105564659515436) (lf 125906229502117) (lf 125906229502117)) (node (lf 116561924366468) (lf 1130537661385048152) (lf 116561924366468) (lf 116561924366468)) (lf 7986815079) (lf 3490127))) (node (node (node (lf 1237127) (lf 7527082309176361648144) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 1044920335231418382) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353681) (lf 9002947938064399990804) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488510992464)) (node (node (lf 96217938927759) (lf 131953610063926) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 1062939682415673380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 8560226089090658467876) (lf 53332287348821) (lf 53332287348821)) (lf 1693418338057388088)) (node (node (lf 963857191810515078) (lf 117658348077086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 140754334187576) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 9076861034940148318264) (lf 778327) (lf 778327)) (lf 3211559)) (node (node (lf 127005338443943) (lf 9298167918430513791028) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094341) (lf 1108016358472204398) (lf 7047094341) (lf 7047094341)) (lf 15503777959) (lf 3514795))) (node (node (node (lf 11275468932) (lf 92369580261406) (lf 11275468932) (lf 11275468932)) (node (lf 62126769446959) (lf 882790749048438804) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 936831191234248726) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367919587536)) (node (node (lf 3288473613) (lf 138552693194836) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 972868789379727398) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 8560181054193896308774) (lf 761931) (lf 761931)) (lf 141304224686305)) (node (node (lf 990895282651873420) (lf 7527055300772736909352) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091061) (lf 140754334285892) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 8781695123058330501190) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260721)) (node (node (lf 57728186064937) (lf 131956428636256) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344237589254090412032012) (lf 1071933684510490636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726091) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 1044920335097200652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747527) (lf 9002749776382260445198) (lf 7449747527) (lf 7449747527)) (lf 130307497500845)) (node (node (lf 95118293049483) (lf 98967589650476) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 891797948437413910) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 828752495148138532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134705544077493)) (node (node (lf 10182836931262867980292) (lf 94568469331996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107974313) (lf 138003205521456) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1062963868517138480) (lf 2056395) (lf 2056395)) (lf 3178765)) (node (node (lf 1297071879068286992) (lf 8855220876281263800364) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 106115624304824) (lf 1071971070926241872) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 9076861061328427384936) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 92368640737296) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 137998239137806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223377) (lf 8781713106670514438158) (lf 6510223377) (lf 6510223377)) (lf 131957436268718)) (node (node (lf 7527046286980976582794) (lf 100067638165556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 137999715532836) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 7674728330355460833316) (lf 119311441649815) (lf 119311441649815)) (lf 7986913385)) (node (node (lf 10256632915856606773254) (lf 92369580261406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 936849887965347896) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 7674737348549831868472) (lf 15101304989) (lf 15101304989)) (lf 3473695)) (node (node (lf 1026915284316102788) (lf 112161729380396) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15436792007) (lf 1130533264412213352) (lf 15436792007) (lf 15436792007)) (lf 7449927719) (lf 3490133))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1071941932995690510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131956429430928) (lf 1153055654958497812) (lf 131956429430928) (lf 131956429430928)) (lf 13577312604388730732592)) (node (node (lf 711647915559436422) (lf 117660629778496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508519) (lf 1130538757407031332) (lf 65424767508519) (lf 65424767508519)) (node (lf 729175) (lf 9076734923155465437220) (lf 729175) (lf 729175)) (lf 2056435)) (node (node (lf 237595) (lf 6420241649148895789096) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1130517868833275972) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 9076689904751377694788) (lf 15101321375) (lf 15101321375)) (lf 3375405)) (node (node (lf 819750800968704134) (lf 9298023804341949300790) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 630859) (lf 140754334679156) (lf 630859) (lf 630859)) (lf 7584161833) (lf 3195245))) (node (node (node (lf 11476770955) (lf 105563719991326) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 936833944576983060) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 7969885235038023893014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986913395)) (node (node (lf 10035389090457605750796) (lf 1753174) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925158) (lf 1062940781927301158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007699) (lf 1153049059096592422) (lf 1007699) (lf 1007699)) (lf 141304157569248)) (node (node (lf 86441664369572064459407374) (lf 7822230227550390878248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 1130522267014070342) (lf 4362592311) (lf 4362592311)) (node (lf 1594336947366314084) (lf 9076770976141740277840) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3359031)) (node (node (lf 128105521160359) (lf 698139315498287116) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 7674737324360576057356) (lf 130305886871749) (lf 130305886871749)) (lf 1941613) (lf 3391869)))) (node (node (node (node (lf 1409392645) (lf 6198808649475800924176) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 1071941932861472780) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879407054918) (lf 1062927584633159694) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 8855504637150434525356)) (node (node (lf 95117487743109) (lf 117659287601196) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177462849682) (lf 1130522263792844822) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 972867685371478052) (lf 1761367) (lf 1761367)) (lf 1103514964915290292)) (node (node (lf 117110136283283) (lf 105563585773596) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717040857256) (lf 129752774836272) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321741) (lf 1062968266563715120) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 1130538760359821392) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 1153056760375722092) (lf 16443613413) (lf 16443613413)) (lf 3457353))) (node (node (node (lf 1105927) (lf 7084324422609508073488) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 882783600545136654) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 738671705970737172) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946281)) (node (node (lf 2080514063) (lf 123157382692916) (lf 2080514063) (lf 2080514063)) (node (lf 101716973625493) (lf 891802896575283236) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 7969885242734605287460) (lf 135804116066455) (lf 135804116066455)) (lf 7986815033)) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 1130531062167699512) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 9002947957855609290808) (lf 16980353229) (lf 16980353229)) (lf 3244321)) (node (node (lf 30239724216359) (lf 123156845821996) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200121478) (lf 1130538761970434152) (lf 126458200121478) (lf 126458200121478)) (lf 16577798375) (lf 3391835))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 140754333843470) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309199059) (lf 7231862349700968775702) (lf 16309199059) (lf 16309199059)) (lf 141303419363561)) (node (node (lf 783713206178758790) (lf 1572928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 828753601303609382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 8707908128071660404772) (lf 123709622509781) (lf 123709622509781)) (lf 14020088513050675347516)) (node (node (lf 1269907) (lf 7527046293573482151976) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1130531062973005892) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 9076734940747651481668) (lf 6510288977) (lf 6510288977)) (lf 3506477)) (node (node (lf 1384489) (lf 112163071557696) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 738667307924226060) (lf 1679437) (lf 1679437)) (lf 131957033582820) (lf 3375473))) (node (node (node (lf 7453250302387237781643) (lf 131951999451166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416572945) (lf 1130531059751780372) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530389) (lf 8560262110191096102934) (lf 119311307530389) (lf 119311307530389)) (lf 16577880243)) (node (node (lf 14026940557) (lf 1966192) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1130537658029604902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 891813885987192880) (lf 1827037) (lf 1827037)) (lf 141303352131776)) (node (node (lf 999903581552459918) (lf 7084369471799921393704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 1130533262130511942) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 9076843033735778336848) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 15637749925) (lf 1130493675819008012) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 6051198666989325418510) (lf 130306155323589) (lf 130306155323589)) (lf 68726792233005) (lf 3506557)))) (node (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307602444) (lf 1130538755796418572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 663629) (lf 9076626824669780443150) (lf 663629) (lf 663629)) (lf 1957999)) (node (node (lf 112711552868493) (lf 1409068) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 1130533258909286422) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1107975676205858852) (lf 65426780905495) (lf 65426780905495)) (lf 135805995245751)) (node (node (lf 117110136283269) (lf 9298239962830412316700) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 138005084799024) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 140753058463792) (lf 8389369941) (lf 8389369941)) (lf 3277077)) (node (node (lf 10773348927599102173188) (lf 98967589650476) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940565911115702276) (lf 1130531064315183192) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443547813) (lf 3490125))) (node (node (node (lf 2617434119) (lf 7527055287578597376016) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 936833944174329870) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 891794094777827348) (lf 62128917192721) (lf 62128917192721)) (lf 62129856716849)) (node (node (lf 87420906365067) (lf 105565330604086) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936804533563976614036) (lf 972867689868099620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 9002902910864219226148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852466233)) (node (node (lf 118208171532423) (lf 8855256897381701435422) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 1130534360702631992) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 9002983986652628320312) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 10847144912192706764806) (lf 7896026214343152943150) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5973352519) (lf 1108015261108060268) (lf 5973352519) (lf 5973352519)) (lf 16040911047) (lf 3375457))) (node (node (node (lf 9664774276) (lf 123155772080156) (lf 9664774276) (lf 9664774276)) (node (lf 35737416622121) (lf 1130494775867523092) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309182611) (lf 8560027923010472411158) (lf 16309182611) (lf 16309182611)) (lf 132507057856721)) (node (node (lf 44531361898509) (lf 1671244) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 891803996086911014) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163414) (lf 936839987327270950) (lf 15034163414) (lf 15034163414)) (lf 141304224719085)) (node (node (lf 85837127663780156267462668) (lf 8855211866882985787432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 1130534361507938372) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474265) (lf 8781587036667273412678) (lf 141302345474265) (lf 141302345474265)) (lf 3522863)) (node (node (lf 57727649128487) (lf 9298239993616737894484) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 882782497342357516) (lf 44535388872717) (lf 44535388872717)) (lf 131957033582760) (lf 3506545))) (node (node (node (lf 42334217707533) (lf 95668786282536) (lf 42334217707533) (lf 42334217707533)) (node (lf 91882494582086001678942224) (lf 140754333892628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510599237781) (lf 9076870023447705403414) (lf 121510599237781) (lf 121510599237781)) (lf 8389566549)) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 138001057775664) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 1098979471933243440) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 6509813789) (lf 117659019165736) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 1130538759688732742) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 9076897076931306881104) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 3154485291) (lf 882790748511567884) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 738668407435853838) (lf 121509793800333) (lf 121509793800333)) (lf 132507057873069) (lf 86871082516496))))))
set_option maxRecDepth 524288 in
private def p24555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bce2c985dc9ccb16c47324ef18d72333a777c5e50c2d3bb617381d28c5b19442da862c9dd719447054ee98b1e175a773c5bb0bad3b9632e8cd0837f16c416981be9dc73334770c6710d453b7e1c4830a9dbb00cc1d54edb8cae175a76cc5b3037d38a62dd8e289daf12c43534ed59996195c6684ed3800e167424083aa9da3121415d81269d9f15ec31944ab895612942894ecd846e06f2765c6150af61a42764c2a30221130635f8ccc897f12fc28084c09d8f015c7034ec58b3a120472243b585a63af2198c04700c50bd62e1804b07690bce179833105e93b0e01180f11a2104c601c816d02613b062c885dc8e2f08d40de80bd0e921f8438b4ebf8016001c0a24ebd8b5600fc0df4ebb81fa0b340df8eb982661d2c3ea87209d6f07e403242c980a20eca162c2c906520b1275ac5290a9a158a3d2c0570f49053625683ae8293053400781489d6700b40d54699861222c234ac6990aea1a5230ec011012236ca30cc61d0ae61862758c6e70acd3abe365852300fe38bc2fb821d1d5b1fd43aac7dd0ea93aae37885689d5307fc11f4ea78b4206ca752c2eb05d207ea381c43104ea1c0a3f7c23f0fde1fc43ad4ea380da02a2750c6711d3f16743494177865a0c9c2a781769d3b234c0c088769d3703fc0a34e998f321fc43d14e978b32378274ac01904320672749c0ff024d3a4603680d09a2301b405646ab8d9a1bca353c6a70af21aaa31bcd0f1a2218dc6864e8f8c221bba746c8f31d1706244324dbf82aa36fc2894e7b822a39ea744c5c503a93a1e430817b10ed3a161be8dfe9d0721940bd887a9d03060443d4e7d830e2192371c18d11ad15ae3718e7c8ad315ac27b85688f0b0c943c887848ee71f943b94e7f8d3a232a73ec85f02f621d273dc53502c939e62b8862a9cef39dc0c6818310dd39de43a818111a139d635286a305d612ea739c2e90975059e0a9816687330e640c6818910b139c62a785629cdf39bc0c08187109d39be42c817b10dd39b60ac81530155115e22b86789cd701b40674e69849a0352733c2030025399616781be9cc70df41c74d499a921af435d8d409a9335243608d869a770a2c1a146b18d661ac469d4e618b8215f272fc0f900c939760f685c10092074272dc06300ca396602280f89caf07cc1134e5588e639123b2c7e10ec9394e3f487609ca32c7c3578b209c9f08041264e4d96820a7c53e4e4b821a19fc53e4e498cfe25ba723c7f30f5b1f943d64da78d96369a722c0290755390e1b8838a8fc71fcc36287058e0a1f8a720c34d0dad38fe28c86d49c7b13fc28884048daf1b2c36b4e3b808e017a71cc7ff02fa2022410c16d10411b5636586d49c6f130c26e4e358d960d4c36b4e338b6a175a339c6cf0ce538c610083428ce719cc28941238d1a1b82059c0ff024502be057800901651a2e34586870af938be1ab85f70db505d60aa81749c5b148c2f88da68f631ec439646e38312060c427439990be061c46841298a6e1b8a092c125001604a21cbc0270b3e0ae40f981b080cf0e64193839680cb019c00380648dff00cc1d346fd800a1bfc37e45eb8bd60f521f6c07107da02b225bc055096e170c1db4e2b8b260e92714c2e503de074a243c583033911e623c84870a250a4e14983429c4f14c42044e258b720ed2708c1531c21388e07f814a8ef71f543bd4e218402089a527ca51149e144a70fc5a1006a0ea270ec7bd0f291cf63f5873c9c3712bc1d84e198b720eca70bc4af0769385608083429c2712b4354407782b201da708c513065e05a2707c5bf1c1b171c1274e0b8bca18a2704c7a10fd9381e2e383b29c0b04140a247258a5e1c92701c11b022a004a700c57b0d2537fe10082529bfb171c1db4def82a637ba6fdc35f07291c4e3f087129bf30d841ca4ded82a637b23d0c7fb0f411c7e3ea871e8fa31f843e84df78a5610126fac6cd0dc537ce3f587928f4b171c0e947078e0e1e923a8c7f10ea137c66d187c08f631c143d847b38f661f1c3ba4de782a6379a6f7c5391bdb0d7c0b34deb86ba3732053c539014d379e29d8de69bd305540ac80ce9bcf0db40b34de58d020d4c36c4de38b9e066464c4de18bca18526efc76d0fca1fca6eec5bd0c51376e100824e8bc316dc2eb45df8bbe15c42f04dd98af215ec3144dd78ae215cc3144dd58b7a1a926e9c5b50bbd1f6e38387da9b770d546dd4dd186ba0e3a6e3c3511b8d373e05181669b9b08041164dcb8d9a0dac30886e49b93173c3264daf8d9636ba6e3c6cb0a4e1a0436c47238fe21c8a6e2c70d0715370e0d08363044d370606581769b7f041c0ba476b8fe21daa6dec4c908a611b26d2cda50c9d36ee29385f30db536e61458db784020d8c1a14db58d960c14340838b0dae1c366d187888e071b2c1ab85f30c961f5c3ec870d0e061e843f786db09c6139a6d9c16702c60d940934db185120b5a6d7c5270db11f262c885d68f1f16741d546318e7618be3f4874481ab18bc2bb863081a7034c00680d48e171c2c3c7475f8e161d7a37dc6fb0f9215ba3aec7dd0eb91d663fd87589b5b03fc0094dab82aa05da6d4c455091d369e32586db1b4b1f646d1c7f10fdd368602280ce8e531fec39447318f8e1cc2273c4e70835367e1898d9d86b60e3a053c153014e1c961b481668e131c24392416582a605926cdc2670c4219326ccc3d10805) (q (ReplayFast.packedGroup 6 0x43e0018cb507863b546438673196a000c66283bd195e17442e68c9500063b146668cd10d5e333c0148c3b157a2aec6638c5b01fa043c16582e11d7a1d2c3ea8721026604bc24b84dd09be11ec239855d0a2604240b68c07008a01d4009410f800616a477b87470e8a1d2c3f587e90faa1c743b087211d9e30ec07e813101b20a0c1c38315053219dc6658415180e03c45ed801702ba043a33bcec51baa1a9c2ba86771c8a0b1c26b83670de504c6014805f008a301c353849702613bde0de8ecf846208dc66585bd1d9e375277ac5bd0d453bc601483309dab19cc0f68049196a000c1de8063005232ba339ced50ce53bb63608cc49dab32940018cb5077a32bc7628ed49dcb0024068461d8a7218720a6c5c302993b5e3e087ab8fe21eaa339ced71989041e3398513020e1182354c0571bf919c631a86f085d70bac00186bd0d5219c46664ed79dae000a771c6b5199d3b5e3608ca49dab1af46664ec98d5e33323d2c2e50f493aee03885129d7301441db4cc785d23b5a488c5c51dd9228635b8cce8007331c0c780028fa7015477e447788ee144a3cac0511cd51de601f8eba8ceb14c4247418f8b7201a602583b2800732d40018045180e331c33a8003196a0114603818f198e01a42ef418f800632d40228c07198e1de42ea818e8ef3000c65a8045180e331c2eb8069882a3b52001ccb500d2000a0a2c02900c501a66638abb192a07e475b85df0abe018c31a8c3b001600a40118caf17b601a42d185bb0b6a16dc6438ccb199e08dc3bc804318b603e40ae814503821d1c3f587cf1dca1e4e10b858507c63bfa0a2c2cb062e0c640a2835b018e05844884779808203f4169849f1d720702034ccc70bbe18d42ee857f0b1e332410b83e300d21e543de87d30bf2178c76a44c19ca609fa001ccb50006331c66283bb195e164c01483ab194a13046528cc5198e3bc46528f19190e33141dd8caf198e164c64a81dd0b66010c2eb8779180e08d40de87450fd21d8478d4779998e33141dd8caf0b26175c6528c3b192a00a478c8c8700be03640788f0d17b61d9c1c4815d0faa1ce426a8194898312242604003800632d22afc02500c50c2e24084dc826b164c76e40039e32321c2d98043194a32540ee81350006301c11a855f037a1d143f487611e2a063e20a8dd7199501a62c98caf0afe3bd400f839e8007331c09a858f1992164c6578f190006321c6528c9503ba063c07f8025092a0c2c00980d901e21d1c0348bdb0fd6006c10b83e30e2202120c7ccc7026a164466685930ae215d40018f19190e329464a8f071876077402184b109ba137c35485550a520b2c2498ed908b21d140a387e902d61ccc0c7838901b2064a09acf19190e329464a81dd0b66010c6638135180e08d40de87450fd21d842af8f0e8ceb16d420a8cca8abf036406e805f00462f6a09ac003157a2aec09a80ff004a12540098075017e3a6c255847f19a2157c270430b80863bda09acf190006321c6528c9503ba010c6638c3b026a19d466782cf1cca1d143f487330ec21de40c780d91e1a175c1c485790b6a0c2c66586b3053208dc6688ccd0d260a0c36f86391991063e02f800900462f6c067816b07120574073818e8ceb16dc25884dd09be14a435186710cea124a09acc3b194a2aec0148ec51c8a017c66682c508f603c4151816317b6057442a40039e32321c6528c9503ba16cc0218cc718b60b3478887470e8a1d2c3f587e90faa1e4c38e87790e4222842bf85930b22163c6578ccd19923b2461d849501b23b8c603816d0e2e000c1d681349dc703c45ed838900360f8c1858683073d3b262c88ccd0b2632bc77a801f1d91228678c8c870086329464a81dd18b63c443a587d50e421d143f487610b66331c7718ccf05e6127c75d8c3b004a125406c88a1180e08d4787c4151e2a38cc66548a1859a331c78685d70b6a332c099823701f63c3c4504ee39e32321c0218ca5192a077462d8f110e8a1fa43b08cc70b6e175c7718c07046a3c6e0708f158c6a3c4e1c482829dc7331c2db85d71e32321c0218ca5192a077462d8f110e8a1fa43bc8761059a3c3424a8c3b1dc632bc7628ccd05463b7a771cc5b194a3c646638c87192a010c0ee8f110e8a1fa43b085b70bae3c3424a8ee29e1b18d40ee80d901e22f6c1c48283050a08dc10b8f0d19953b8e66385b71e32321c0218ca5192a077462d8f110e8e1fac38e85b318763aec00f80fd092e3b8c7898f149dc7316c07e8ca508c604441518ee29e33331c2dd8ca503e216242ee8ec1195e163c6668cc900c600940118c3b058a2f6c77a82a307c622d478c88b29dbb120c76e477d8ff61df41924f198a621032764c0fd1d913c5e07e8467003e044215ac2b51c8a32ba77ac5930b223bd46574f15999a0a8c23481109e27164433886970d221aa41458367057d3c461668ed8892b009402f4491892213e424a4f0f8182004a786c65119913bde76c8e6505963bdc6674f0b8a6a058a778c5b71de13c2601180629e0f1acc6674f05837a0a0c729ce530e893c0e2ee85750d453c061bd82ed06520e3a2c4c5bb03e23bca15ac483090a162465742b1856a0ac41a14eff8bc617e277ec5b91c2d3bee16f83429df308c40684401805e10021ffc3ff07e2144a77bc4b102953bd62348ccc9dcb3b9466445898b123332200c4010751) (ReplayFast.packedGroup 6 0x31746548cbd03260efc6034193871205b407180390aae32140c982cd046a1ccc31781b8999305c41c18385039d331e1af8164998b0dfc0b84cbf851a042265ecc97077e324a65dc1f10092018265bc5c103a6004c1488108996314e40b14c5798b20ee462b4c638a121012468c5030ac51366468804b1c4a136465883c719a530d661a8c550546318a247c3a9074e167424746fd8a9e05ca00bc0fd002e01ac37e45578aae32da65ac413082232f23c7c4890f1d32ce02583b0995f012c7124ca9994e32a41df8c9703ba3222653cca3077e329a62ecc5d077e3162656c3d300ed325662f83c1158a2b0c2894c5f956e2ae4289430b98be0f0462c4131808e3254712830b0052002c00188d1028e052c1c181311b5532a66428ca303ba324a601cc050772300a64ac30b0052011c64a8002994b011c1d84c95876222864508cb9078e32b226cc3cb078a32ca185c047000613641d8830b00c607e4600841119450c2e023830b00c5321e03883f10bd50c2e02380030762217c55d841119720f1c656830b197e1abc6608ea50d4d316e01d82350b5606f261dc5bf076d30e665483c11945217e60583c118091fee606885f0c8a1fec1dc82491965303664983c119312ffe60583c7180522de60483cb18150a0e1418e53037122861e083b9196520be2cc83a88ff719143218cd689b3011c26c80628fd31d9c2ef47e58cae177a39cc0890025136639c81f1000613641e084111815136602383b115761fa417c8c9319720e241e38cad1d8a32fc26c8c0d18720b14151882f0ece22c226cccbf05f213642418c39058a0a8c21388b68ec3376477a473985f2000c0238e3b01f21ce41df8c0709be30343b0876708222ffc1c483ad119d1d9e37680668ec30ee417c841117ee300c76282c5181e10a43fd473985f207ec3f281d70762324c6428c05071208d401d876111421d9c31a8738981b03fc74d814b07061fc62a78daa8ecf00ec64982350852104c7828cbd0b46375c2eb47618712234465b82490aae32ec321873985061d843b3862f0e7206e43f88192980f10446044bdb8a5e058a55ec411081e303255dc7e9196e0f0466949118c863c12468c8d1196e0ee465848d1878a0efc65648a18aaa137a42fcc930c8a32e2417c2f9196e324c65c8c390c8a0f1c6568ec5058a32fc3fdc2a311711fc60b582cb0291001638f80048fd7234443a817d10bd1fa61e583bf19711f9607180ed17fd1f862e28e748e2f00ec38b47dd8d9638b23eac1531b651f2e1ab8eae8f2718e43c947c780863c42358c6af0d611f163658e2e82471b3409147bd8a72373a36ec6cb0db9057e0a7815e82df05440b747bb870a37023dcc6cb1b751e463658de48db31b2c36c46db8d961b6a3bbc7910eed1c9e3c887268f071f1c3c147b78f8e1f123d7c7c70f5d1e9e3e387a68f3f1f1c3cf47198f7a1c6238ac7bd0e291e763ee879c8f2f1f743cb471b8fba1c6a3b6c7e50ed91e063f887808e031fc438047998fe21e623dac7fb0f691dbe3fd876e8e731f5439c47378fc21cda388c7eb0e211be63f486f88adf1f2c2b744f58f7213d23dac7b509e91e0e3dd84f48f031edc27a43258f060c923bfc78106491c063bf8324800b1c0400246f98df20012410c6df0b2e3b2a40fc57b0c291f3e0a98f0a8f4b16fc1d7474589ae3ad2392c0431db1115e36784568e43161c74a41298d9a04a238ec37d1ba1015602a8e1a8dcb015470b46e182a61c92084c157021119e6367867882c3054c0b0416382a6058a0b4c15302d119de36686e082e705540b9417982aa05e20b8c15502e1188e36686e48a6f0d646d742dd80a638a2123c5371b9502ce1fc83a880830ce419982ee80072af40018abb0082011c3118cb5016600f40218c07190e0b740eb8677192a079c12346778c4632d40598043190e010402382dd03ae000c55d805d004a008c61d8bdb192a079c6688ca505ca0c641c6816101ce19ce0ae881e85bb188c65a80b30086321c01e8c070082011c55d8abd0ce619dc16e8247994a0b940e780c7048e09047028343062e0d6c18c42dd8082188c65a80b300860b7464346778082011c339805d00462f6c64a80e7105d19ce3118cb50166010c643804103da0b7465246238082011c3118e1b1989128e31a8628845f02fc009422b83da1e92099c22b065608ba020c4a30266012462d80411c0e32d2251c1330092381c059413398b6321c251803f016604cc662862380960ecc00185c31dc504ce01f80b3029a333c1698003192a077c75e874b0faa1c84311813301f603f461d80251da23b22311c04b092e0ec2251c003194a3bb462d8c87194a000c01f80b3029a228223dc0e11041100602582eb8b7e0eca16ec0030d820b7466242498b321002098c54f09bd04be1c08db8821f07b40248e5d0b82090c1248130816732d400180b307863312059c10f196a000c55e8abb025e0ef42e885cd195e3b142418e450dfe333426e84e10ae215cc2cc83d7016614ac35e86af0a9a332462d8ca5199e128c28983f117b60bac6438c95000616a410b80e708f61d1c3a287eb0fd21f3c3b085f904fe188c1188633199511ee0018ebd05963bda175c04903da244216ec6b7199e171425882ea81670094023805f01fe02cc009809d0a720ad61e984088263074c16e8342825f000c2bf85810569))) (q (ReplayFast.packedGroup 6 0x16960ae8850889f2fd400f8d7d1a42157c2278cdd0266078c109842712b9113e5fa8c4d02ba125417c8d2117822efc013812f0b2a22dc0d881af19e231f4179836303ba0b340b08904803f12544b8801f1b26244424a85df089e03d402c8c311c3210546b5401f922234842d28cf103ba125400f85b50cb2177c22785d703ee03dc07a857f19ba2fd46188bfd007618c40984911922208aa3a0c16d1279169660684958456363c35e8d951d8a35745fc84951d8e33c224acd8f04561af46ca8ec51aba169424a804b17f116962d28d7d1a42079c06c80f518620e242e68c54892b363c11586bd1b2a3b146ae8495189a1d045fcc3bd1ad51d061158d2103ce007c02a87411965169611586bd1b2a3b141e38d5c8b4701142b6c0f100bd007e00f8d8f0b4a16a42b6401f8b4634845fc8d7d003e075c0f185dd0b2a33725fccbf919e230360f885df12e3198c6cb401f803e33c42d985af0adb35ac2008d92803f08ac2d1856d05f22f045df80490b1207c40978d5d0abe3b0466e8021189a0b146ca801f053e11a43a1896f077238746b5839f1bfa10cc26b897097f316cc5fc4bfd8032084c0ce401f803e0a7c0cf48b7804e07dc19845db8086011c690805f00120054013802319ba2fd4109819d097f22dc39d422b897e012c2ed822b19ba1dc601380628e2b027c20345db845633740fb8d8f1b0a07cc3b844bf8e2a35ac1158cdd097e36140fb859507760efc6ae8d7d1c3e03d42228c310bb616d420a8d92825f07dc0138049025d2af62ca81ae8e2b363c1158cdd1b0a1aec6ca86c1072e351a115cd85097e08ac07a8d7d0e2a0efc6b54715808a38646be83cb1b1d08ae25f80d91a4230c46428c7d008e31645fe8d7d01ee2fd400c82130e2a35ac70c8d8f18a2121c39d873f0c5e1d9462d828519e20e241154715986212fc5fe8d7d01ee2fd40358d210426006455e8c8518fa3164023802901b2361401e83c31b1e06441eb80850e1e1c543178743033a15b40988c0d00c52ff66428c7d1862011c208841317fa35aa115c22b1a8d32166188c851afa32546c78ca388222fe264acc851afa0f2c6c24c8b88262ff2642c12b1862065c25f8d851a4203dc5fa8133042605b443481730dfa154444c84cb112d315e0358213003200e407e815d01061be43874abd897e36146908d5d18ae31f455e81d703ca07646c78cf1009216ec64280f501ee30c45fa855f1d8200e40358c4d1b2a0a940024c878a02158a55ecabd190b32146be4abd9aba065c25f8d2101ee2fd4099821310fa016455e4c859aba0f146c24c61883a35740cb8d2117ea04cc2038c5d84260f7c4494c579aba011c55ecabd1b0912fe6c284bf1ad6315c01483bb1ab931660f281d903c6363c67882dd1a8d12fe25f80471b0a315c0148d5d079238646c74c579c7612fa62ac03b046a16ac7824c518c7a2ff261ac0471c3112fe61a8d6b009612fc6088bf4986b12fc5fa8d8500460f0c61a8d8e9873075c0324c35877e0eec6be8d5d0b2602ca608c02300bd303e2da8eda981b07c467844bf9b0a12fc6188045157a3574605c02900bd2af61e483bb157a363a097c5bb0b2a074c0e881b1025e06ba406c5a1036112fe69080dd00f2361440684bf0096017c0138cdd0266084c400480d899e2032604c803101209644004c0786ba0e3c602c3330459300e2d081ae9803011c02e4bff804e06aa5fec2eb1b25001600f80fd000a3c5a5fcc18f1ad52fde1e083b91b1e04d46ae4bd98042067a55ece191ad51d0624b877918f91c7e38f8740957700a4030497985f20bcc1668978922315846cb47718d82351a206c77105ad101e20384fb081922de3178ef9037911fe07f822f1d3511de23f847691430dec1c8485f841215f23fdc10900251f96037820a8e6f07743e3473386fe0e5226cc5b50b1e19442ec430b8b1e176217ac32b02cd0b7e16f814a8507018c01180f88327045c0844131846a06f2071c00301c604c45fe80491bfa300c42f802903e2018a098c0e30326000c1418caf180a300c0988ef30b6a2af2098c13101c62fe40018193050632bc601813517ee30142d981d703f230041d687788507217c6058bff05ea3b1460886af181d038e0718283009207c403180231cbd0a0e07180491bfa064c0988003114200a402f806303da000c6fe8c0d18720c2c07c816d07121fec26f86fd10ee1d9c43740e38006104407141918052164c1d440e38322038c6598003196a1f9466140e3832207e40eb8cb3032604c400180e309b203e43998039085210446518c8519260b3411a838905051cce0718c5918aa315c6288c53007a16cc12482350712244463044d989b2104464244d989b207e42088ca319260b341c488071e02202226cc1f918ae314c762813501ca30d41628804832332cc0c884d88aaf140c2b344d980ca155c0c941919966000c26c819302620c2c0eb81910aaf000c45080f9082232d46438cc309be13742ae852908e632520c8cc0d114200a402f800d007208d42ab81bd0e921d9439b80e502da1c5c2148427082201ac13f8bd9041a02a40ad81908aaf16ac2d98cb889b332141e08c8a8327000c26c8193116e302465783bf1809136626c8029009237f403181f1157506e62db85dc8327064c0018cb3157607e426c8593000632d42da85dc8327000c0988cb3194e) (q (ReplayFast.packedGroup 6 0xaa634083570be61b5c3f987f50eda1d54154477d813a058a107c6810bee3b446da87ed0fe61df43b6820e9df314b477c4f0b8a321e423e5c1ff04b61f2a783c685055537d61b08df49dfb013c0e74ea583fe02ec11f4ca38cfe114c75287f28ebf02ec393c23f0ebe106a1aac35519461a1439387f91da122062cb88810c2d3be63758df49bc70dec1c747538a461b6a17ec26f1bc50a9e3f18536843f0d3c14482fd03320a9c3a9821e835b166c0d6423d836e08f2642c681055913ae2948c8486470fa42758558855309bc0cc821b06460aa277bc10b02c13bbe0e1824e9ddb145426885589dcb06b4771c59f0b36188a76dc09d1bdd3b660ff825d04393b560cc82a89da317dc29186dc9d9f0db46fa4ecd8a461f123a9c76d0ea5083e191820f05513b2e18f82a89d93137475ec54d0acd3ad62cb8eee9d5f121426e4ea58f5a11b274dc6050bfe15f274ac311071d39d62e7864e9abb0dac6ae4e5b888614ac2b14e2f812e022c0094e2d8886027c30888d09c53140c20443d98f6a1eb41ec846a9c37101470bc59907551e0e3c187f69c0b371436c4dfd85121a146d64de587161c3436d43e598ee0f926e8c3cf07c936b61a98dac9b9f0ddc2a4812d0d3a05bc16b87730e5935762968d5c9b37108c6cd4db386d236ca6e5c459021137060e58dbb818a09326aec6e71ab936e637384470ad136ce2978c309b5f166c0d84dad85561db43f986d884f3173c13c864e9b3b369436a4d9783420b026cac35d1969364e04d8de69b1f15a46c2c44711ed35f61e7841a91a323442044d6b808a035a6aec6091be9351e3fb8d218f6e15623b8c1f30ee133c6305809f0459337628f879099af3ab410d4cd186c232d2645c3851915313e0868c4e999f377c1554ccd9b461e42665c51f0cfe1b62661c67f0a6d32f608e816499771fd43ce8cb9879e0fa265ac37d072932a61be825288eb11d42894ca78a5e331a642c54d1909328e1a7851d01023256086815e9917031c3f84c8589ae15923d4c0c704a51d7e3af87a88d871b0c38287f298fb170c0344c778f3e1fda630c59f035931663f987050d9130ae615816d18ed31461ea8512989b1fd43ce83e89863026c0b34c0d86f60c346ce4bf9806206aa5fbc08112412fd60e1824c978316540d64bbf8a5e37b24b8c52f02cd25762c68bfc927b200c05d87fe9253165401381ae922301346d641bd8b6606f2478c65b0c511dfe11f875d0efd22de02882ea910315ec34b483586be0e3a2edc5a10bb51ece3d984a0838300c40e047a58aa236aa3c7c05305ca074a3b4c0310b3e0af40d8474d884223c238fc02f074d1c662c18bfc8bd701c42f5470f8eca09fa37cc20b068515ce2bd85730d2d176e01a83aa822304440cf44f58b4202ca24ac593016500ce019878e816700bc059444f87d20bce3ce84f4850316bc766422b85ee0c520e0c1f50b2a04be15b81b082231c7c08840398b8e074200fc01f03ae00e4011806300ca012c02280f7025e35aa00fc0390046007c6b5804b00be03dc0788d7d191630c207ec04900c5007e01c801f1a8e03f46c78eb701ee03c4097cd7d082230c207ec039004608ac00f8d471a4203f40068049008a33c46188c5b0e8e1cf41e08d7d01ee01940f98cdd077a35741fc83a7015a120c1068c4d003a121a07ec0390046017c07b83c11af900e601c81d7003e351c0f68cf11a4204bc63e803f03f2363c2d581f319ba2fd400c8213090e1cec3178131186201140de82371b2608c41758d6b078235f405ec0f51dca017a01cc12f18fa2fd400f8d471a4203f46be806501b203d4618806b007205b41798007009601246b58cf1046a16cc05e87170e3207640ef874d0ed233746c781c10b2a177c16581af0c6a0c64106838705010bce07e8d7d00ca03d461880d9025e31f45fa8d210abe018c626802718ae337207ec41d01fa00a472d40fd9a422fd4075812f18fa357400d83df05e630c4035803901fa012c1dc8d6a81fb04bc63e8bf51a42157c0318c4d004e03f466e82130df21c3c04242f3808a018c0138c6119b904be5fa812f1de2357400d80471a42157c0328331189a03640138cdd02663164109858d17fa1cfc38982f31afa03d4618806b02ba020a179c41d07be101c4ab412f803e351c1158d2103ae07cc0fc81ed19ba363c6788583042616ac5fe873b0e7e18bc3b28c5b186204bc6be864501d609fc1e082371ad6364c25787a4825f08ac07a85db00aa35aa00fc22b092a007c6be812f089e0bcc63e87d31c7635ac01483b91ab9113e227888112210bce0958d21003e35f42278bf501d604bc24a82f903ee07c466e813319e20bcc10982cd1069113e09780231c7631f424a8023025e32ec678801f1afa0be4690812b059a0bcc0768806825f113c097849505f2348445b85df1102244401180f1066230c437e876718fa0e240b68928910304bc24a82f90b123bc467882f318fa0b34440491197ea04bc00f8d7d1aba101c1ef8882916f007c6be84951a4207dc66e8911186203c45fa81330426318424a822b0b2604d445b8e449223007c6be8ca30929113e00f8d7d092a113c6518c30825f12546908bc1177e078c0ee8cdd025e33c2227c045089e2416011856c889f2fd4022801f1afa08ac24a8d211c3235ac22781f719ba04cc270821317ee22de5fa8c4d0f9e) (ReplayFast.packedGroup 6 0x3d245038b8f170e18f47a68039002608c401382270006079438c890112ae1cfc03e870e9e9b212c7a48b8712123d2e5a683bd16d13d2641c884b12123d0e7038f429e8f2d540f28ab29e873d0c1dc83c716e13d0e5a4840f16b93cfe79d8f31121237a41e38a0f04262b0a798ca070426000a6f4cf3f13fd259e32e85d8909720e42dd81f1002a163c2ee483992ce212c4b38de912ce037c79d832d067e089c7a1883915523cc445b8f338a22141c27f850d1406084c62f4f3182a63ca401288b700b629ac79c8a02907320e44b3c33f1e66037c00a8335049a259c79b862d1e8a24241e38f309e8b291c11a8aea8c5b179431649679e66037c7a280eb066a0cfc1268f43065a3cec113815702b22424009896715523d1c1098ab3078e2b0a7a3c83100b6253a4b3c5110a0e13fc28689671c322b7c0ec8c5e9e8b0cd419f824d1e763ccc06f89f913da27d40ec80e5046a3ca44b3c51109fe00a42028967083e20fa4b3c05b083e259a7a1cf451e66055c0ac83b91e86104451a4f459e66212c41c890907820ee45aa490982ae05647a14839802a163c484883890970cfc19a884a9e8700a40094f3f84262aca799ca0701be039c57180df02ae05647998f3f03b23d040014f3f82ae056479f8f41804e004a79fca0701be0cfc0ab832d02b2089c00182130026054c012805b14de3ce60ae89009733194c5cc4f339bd22b8c50380df067e055c196833502b2093451f82350026009c11380031e5f084c41840858e220212775c58f0ca238ca5a2c2270c31212e1278f3290870e245a241f583ea177a41dc843107620dc12e884a90770964133883a908720c477588429c03380430a4eeb84e620f2730c33f066a05640aa80d71c1b3834164471983ca1c6250dc5e51cc116960ed8aac81bf037c5888015143616941e483cb1602267458445a59436037c58883c90b4938f617386a496c30ef45804a1b81be2c447948b0d13f600a40128b0114c20ef41e38b0502ba286c516815302aa051c5428a7982da213a50dcf2d1611051e0ab8155095e051a4cec59907ef0fdc1d440df81be3ca2484c33f066a05640aa85b50b76093c06b48478cbe177a40dc5770c35037e0148b0113f6005419f833501be16d42dd85b916362b4c1278b0510360ee4584481b804a29840a9865f1e5628b42ef815d01b608ec02d881a81bf009400a8eeb004e00542c785d700522c0400a858f13f6197c5848e3d07be17745568a61067e0cb419a833b02b2055402d81f103f2093c57e82bf019a0a7c51680df108d20e632885d688170b3c4b540159e52005420585a580522c02205c01513f62c5c794840b0432009c556440b89fe14441cd840b002a27ec58b83e31e520cb419f822d02a62434012815d14c10056794832d067e08b400a8a13004e3c9c2d2465981d60f7c41c45a5804a29e40a985a4819f01ac06e8084802b0cb419f822d1e52033c00a46318c621c82067c909042e054c0148025019e169453340cf89fe1444014840b004a009c10b83e3131229640678a6f0c8603ac4d5883900b6255c0ec83b914ba29ac2e0860303a1033e196833b05d629ac1de8a750b6a19643e482c7019e266e0fc85de9313054c79f49098a2213fc0148027004a102c4ff8f271336283c48489890b6a19643e4490993de27d44ff832d09fe0cec2868a1b058e124c484499b85d626661de8a02819f13fc288840b065a054c28686230926033c4cb890d135a26a4342810d14f5033e1f18f2f164e2d8453386590546266c2f8899c802b0cb419f822d1e520cd400a82530a2213fc014802708163c9c06780f513133cbc44940cf82b2055419f8335002a033c129490988d20a944cc45f98e7a1d8a00ac32d067e08b47948f3b1e823c9c4c489f5002a075c0f281d9141e3cf44fc40158b0e00a431c85e3002a054c0aa819d0e7e1f443b285f91e5e3cac4f68239121224c40bd827e9e5705640aa8f2a931313fc2888f290052102c196833f045a3cec7a086390bc63c9c0ac81551e7226242c387210e7e1f443b287930bf23cbc7a18f2b14693d0e11c80dd04fd2626014815902aa2acc1f1898912ae08e402d80cd144d3ce60148f431e722aca7a1c1d7005207940ec89af07c62d5479e8ada9e833c9c0148a170a2213fc2058f3916b93cfe0ae890c9e7b16ec0e84f3b804e3ca279cc3e3135d3c9e79c8f2714253ce61098217158d3cde79b8239046a2bca79bc5110a0e13fc2868a291e6b08dc5274f3382b2055406b4f3195b608d451a4f2f9e5e0f841ee89fe9e5f281c1f18b4c95533cbc0f281df15513cbe56181d915d53cb607a8de89e5703d40664f2982ae05640094f27842a27d2091c53306ce048a301c627076517f62fe86030af93c960e385c89e4714d403a806d0a260cbc0b34f219bce00ac787413f827204fc0094f1f840e094a78ec51719713c6e1c18551028205d234bc5790ae21a5a47ec383027a05c2412c0a302d1207647e881d02fe209247ec189030623f2156cdb504260ab278cc1c304a13b461b68676989b148c6268ed09d9f14ec7674f0f8a763c3a6efc34904b23c626ddc32b064e07146dd42559bbe0ab2128c255066609423e2c5171a8e1f1278cc1ff043939d61378e748f070f3c3c14f1788a61ed278ac1c30082093a788c09d1bcd3c3e1b681649e1b0db46f383fb0251)))) (q (q (ReplayFast.packedGroup 6 0x2c22112c59b044a06ba4ccc1d7008e0374011833092b316dc779490395060774542485d95be0774582483383ce077c56b482387f639b226cc0f101b900160eb80050b4a0114024804b008e2a0c5428a23151e077c54c84d9082a2a822d2c1d71e120372002c00508f7001c01180dc88cf39bc71c87fc800b001409581d7065a0cd419d8467009207d42c781b90bbe0bdc32e83950631119e0eb806283eb2aa458885a515a5001600281d70b3607d40d74397904628b20fac22501ba01140eb8e5e82230374022804b161228b42088b04800b075c0a38c3901ee0374024804b0222166c0d882b7000904460eb884715522c445698467077a11ea002cc3901ee0374025804901ea051c17c81d709fe14342cd83970362124c002811114ba29840ef8a750cbe07d2088c12b03ae054c283850d02aa137426181b909c2158432c8a55005f057453c4005866a0cfc12680dd006e04ac0a985070a1a12ec088800514e22c345218a0b046a05744294005853200bc51d8b4914d6280c0358004805f00bc1dd8a66805f126c0a9802f1066217223dcb7103b62ada233cab303b62d52088c50d09fe1234283812b09762b9c56f8adb14ba00be24d846711c1005600a802f008a292a06dc58b054a0442017c015120611ec5ac802f1716036c4ac816d02aa1ffa4acc95900b200524acc0b513322bbc23d8b59002a001c0178b8b067e0cb419a815500ca03dc58b824d045a08d4601816d1e4e24c206dc0d912b2036c509492582da24924ccc049002911ee00a8007067e0cb402280490096011c5258aef16ea2a742d983bd175a26640fb8abd045a07dc0178b8b02aa03dc75b8b171672077423d4999953a00bc5c58aef067e0cb40a981591332284c07b822901512666563816d00d6036c58b81d90e2d005600a898980463ca24acc02307f239b2485c0f71213008c030402f805e24245254903808e2a72017c90b1206284c20e833f065a08a4078851102a613fc0ac80af015200bc201490b9216240c509802d065a0cec0258b7507820ee41df8bad16b22e840fb8595157a064409a8ed30362027c75b82c29217240c509802d1e51240e4848a4b00f2240a484c41308222eec2008b749207011400a49018a4e0d6436d48fb828e012c51a83bd1475212e52383c11475015e41d841308222de201cc057007121263aa878c9077144428384ff0a1a28fc527840f1475208e52381df14511c3e0aa81530e1d207638c86738bf209fa260c23709820a02301c16d1045037e06e80df13f6036c0228a2c81bf039c070804513d9037600a8603028e037419f832d01be089c0d18f2881bf055c0ac8f41002a180c0a380dd01be054c40e80e71092084c41d8f29004a19cc52c484982ae0564400883980b6004a40ec60301be20e479589ed1092038440e48498c0600540a380dd1077016c7944839802a180c0a380dd067e0cd441d8253049e398441c483b802a180c0a380dd067e0cd479682eb049a20e60f88658903b005430180df065a0cd479589ed100608e411a8a1713f2195472e8817871e20ea387c81d109119664ff8999141d0fde32c83f7077a0f245b6465996922d541e18b5087ef20e45b841478b3200a41fb40dd81ba180c06f8511067e0cb40a9850709fe14340aa8063004e0094113865910fa37a438789f514b2039c0ae88fb102e03d4513816d077a0f245408c5f028e2afa387c063065a0cfc01382270cb221f401280df0e1e084c4f7470f8cb20cb419f8063004e089c06f81530e1e27fc03280dd0c06037c19f833501ea27b41de8a0305d6285c129823910fd1c3e1098f388cb3018c01380dd0cb2037c5548e070e1d20ce4ff8b2702ba0adc533470f83ca3d1c1de8ab681bb1964507860301be055c0ac88331e5a291c3878f3b109603745548ac30b82078c62b8b350f1e2a6241cc3bb17391c3e32c8a0f02ae05643878838909729d401280129073196450780df067e055c196815302b2004c01382271586084c48048338cb2283c06f883310960cfc19a82531071212e7968602907319645d886031e5600e4523841516e120ce5d8833f02ae0cd40ac8aeb049e08dc4198f41155120ce0ab815302b2240c387c013004a057453a46598c06211c00a4603802a20e438786030cb22e1c0f884d88cb3055c0ac8f410c06037c387865912122d3400a85e50a2213fc202833f065a14341138f31000607947948957004a2e641ce861712b2165c2494659907224243018a070a2213fc20280df067e055c196815903da07ac1138f310026000c597832d02a60cec012805b14de0afc4c4829f121601f441946038a2213fc41c8909080a037c19f8157065a056442580eb0c0607c40f582270026016c32c83c71bd2200232ccb551586084c32c460392123cfc3018f4387820f1c5a4460381be3cfc00a883912121c3c2e084d903a20cfc0ab832d02b2004c01382270c8a0f1c3018de91e8e257a79fc0150a2213fc48484050e1e136406f884b067e055c196815916aa0f7c0098027004a089c5618a75042626225cacb5507722dc2425c70f002a2e5442584d9141d212e484884a972b20e448489ff03e20f1c507484b878e27fa387c8391212212c38781ed1e862d345c38b2f07920ef45c18b69029a1adc5ca470f9096144427f88391212101406f833f02ae0cb40a981591e7e) (q (ReplayFast.packedGroup 6 0xd8c0d28a54950b00340e74a8388760fa2110c22106852a060ba804d1b5524261b181190142058202ec05d121200940b04a799c8e1b5253ac5b70d4929c60228e9094df17343264a6b8d7a1932533c04702952986005814a94bb01240e94a5986fa367a302c1fb00923a220d3c605034d2956050822691f714d447d4a4f800e073a525c34d0db1291e2f7821c948716d42be4a3f8c1604ca51dc5cd0d911b7e2f786df0436065c16041298c0e04a251ac5cd0c9d28c627b8e28945b1b441028342945301140304a278be607fc10d4a2388560eb420c4a1782ae0a346db49ff819627fa509cecd18ee2172412c1191049283e6d5806d1311282e08981190025281e03e879d10b1217629185f710b9280e09f817491d701e46ef487591d604b443a49ff8192004a387c1751b7e052a307c53906ca1c3c31681650c1e18744fdc113002527d612789f504a5082e1e883d3041527be0b289ef02cd27e642f834293eb013c0e949ef805602b24f6c16702ca00ac6884999851e0d0a4c4c1751b560134068496f8022052a4b3c049039d24a60d2813292070abc1a148fb823a05a243fc2b702650ff629a83fc90bb01fc42cc4251971212e1c1834290871d546ef484186ca1c3a284c50908051d4e2f88752907f0d940b241a786c6069c41dc2010451189631286270af920ce0a98f22904714b4716481783be315230ec0090c3900de2c580368f7b108478e42a9860e0aa23ddc3631b2d0b7e08282de826300ec09841bd808606f238bc36918611c3e29a8cbc8cbf0dfc3f84659869a36d2328cd490d5e1adc35a8d3e8c5b054c3de460f82aa1eea288c035180514361b08ef88a0f14ec76844ff83ee24a226cc0351d4d11ee0b38f2101590ff60b2816700da380a1fbc33b0afa1b3c1478db68677071c3138dda866b283450585128617099c72142db8dd237e216cc54f0dda159a0fac38117e906be19c8329034208a2088c34d1995039629c816681bf184409440dd87de0ff428940ab85b60c7c16c40a9808e388a02bc5610ddd00de152819e802f11a4152896e800b00dc0028015808a1362002c037002e001400a833f066a1444025804900b2093402b839b07ee3bac0548f3710fd015e00a80170a22012c02b8b6d14862d440a384111705015e19a833f002a00dc2888049049a0164023804b000a015c0a38b01146a2b6c11a887e80af141c286801709760cd419f824d000a015c5b4830b1526126c4b44057802a0efc1e58a3b16e23bac2098b78806f005c00a833f066a00dc06e80df00960124022824d00ae200c07280ab1621039600b803701ba037c19a8049067e0114126880300ae012c00a8f4501570fdc0a3830b07820f2c5b64057806e037402585070a1a005c02384bb066a012419f8045049a037c00280151dd602a479b805703ee20a2054c04b09fd015e06e804b008a0cd4024833f049a037c79b883310820eb4799403788f6005c00a865f049200dc794804b00920fdc2da8056806f005423d8249006e017c00b804b07ed00de00a847b015639b40ac81530152183c2eb4017802e012c288401783ea0054088801701ba09247a18f4a802f044423d81f5000a0054196833b00920114316801715be2da451d8c5b046a191407287490eca3d0c13f85991d8a3914124820d1e66120c0d781b303e60b0a00bc1f50222011400b83c1147d005e0fa81110c5a01240238037000a00541de83c1169a2b8c54985991c8a092462d8483140e1d1c00b8a6e8c5b2c141e08b08822311ec0fa8111000a00540a3865f0c5a0374387865116c22c12328c0470092196456f8a03151e16ac328470f808a23ea32cc047009216a41de865915b6194454541f58222001400a8b1116e211ec0fa865f0c5a03745078049008a011c5758a47153216cc328c06b02da1c5a0fac11116e200545c381f5008a104442541f581ba09240fa430b86162c22088c0150b1e04447738111002a163c7198111000a0cfc19a824f0ca214440228f371046205c387883381be0cfc1968831105207dc113481781be0cb419a820d0bbe01640fc88169047005428880070222197c12480570e1f01642ef405780ae2d745c783b916f1015e19f8335049e015a32fc0f710451956010858d0339194628884ff960a2c6c02284151459044608885b7002a197432f85110a0e13fc28680470986159c26f4111822214464c480dc822300542c78007022202ac02c85dc8157054c0ac80a90c1602aa088c0150ca20cd4288865f067e13fc06f80450092093432a8111080a3cdc72c883f00ae107c5c74655866a012402380070cba163c196833b0a1a3b14722882f0bfa19e4779805903f20bb41c886a709ae1c3c4218b2280af05540698057107610545b4462d81b2208c06f45a583160614427439782fe2162185cae3046a28fa002c005002908962c7896683eb2e545c340058b4a012c0248045000a18b40fa8397044a217420a8af303c22ec2112cb3510662bf20fac5a500960114316800503ea28c45958415167907d628389990b4a012c28681d703ea197c18585b709860114024822514520774516462d83ea195419a85a5008a0cfc0248e68844b169402580491332055442e8903075a05b443941f5866a1694022833f009209340258007000a075c03280f9044a07d44f6862d00ad27b65718b2f03ba) (ReplayFast.packedGroup 6 0x51c0598c03071e08b45068389042e261a3a4cb2d0d822dba2cfc5a9004e38ec06c859f165a2c1c5708c570b7a2dec31e82370d4e0b2c0dd87490eca3c4a2cfc6cf077a0f0435180271c760364197833d0ae216f426f84dd0e96167c6568ae517222d3c31e8ec509061304161820d0365167e0138e3b01b2158407a84430b3e387c56e8b2914720e2440b474b96062c2c22183a88d5b02cc116459f8c7a2f2a0fbc1f303d607dc0eb8341066e2cdc5768b13137a2dcc2cf874b05960b3c5db86ad0ae216f41278bb3046e1a9c58984b1173e103c20a83bb171229245ab80f5016620f2356c6cf189a1dec356474b96262cdc19783370e960e3c62d474b95da2dcc2d98043004e0cdc19e82ef0f8e16f45d98b13166e0cbc19b838f07121d2c06c8e3a8f8f1b3c62686a30ef72d5c25883bb173d1d2e36682371e0a18d43788bb88b3f07dc0f58aed137a2dcc0f98b3703ae0cdc19e82ed15361f1c166874b0ef62c4c59b86cf065e0cdc366838f07123b7c4e782990d02167c5da49bd83ee2c4c0f58aed03e634446748aed166e2a6c166833d066e0bb41a08d19116e093c4de4d1995da2cdc54d82cd067a0cdc17683411a9134460fb81eb15da07cc59b8341066e0cf425b8bb705de0b3c6888d191a9309344decb13166e0cbc19b89bc9a3334440fb81eb15da07cc59b84b7176e0b3c19e833705de2c4c1a0832f116e093c4dec38f071226f2688c1f7162607ac5768ce9846e08d45d988b7149132f60ba80d2995b2b940218b6a992b158c3554c638b7e18ca62dc389117d20f65088b37065e0cdc1c780e7071220f262bc6cf0d4531562de8632989b1b4436785a10af916a62d485ab15c130e636086b516852d063578b4098631adc5d44b3b9676051c5984c039746051c5c2467786c219da030c04903da018225fc4bf0ca917e62fc828497ef0d7c0b04bf58a62318c2494bbb8a9e0dfc0ba4bb1808e157a5d6c131019e1c4c3a4427d808608dc1408e5304f92e86022805e973b0d7c5b64b9991b62fdc44d4b959c3a0e7a5c7c53109152e2e1bf86d68cef1bac33b4a4b8a52135c6d447b58a4e15646f8853688d70d84375839487b71f8c525431d89a219fc29186cb08a6150477687bf0f821eac6d1846b0db21b5418e83db0f692e1e3ed87c282530d843748128894315242504a3586ee28d201bc01d006d117e14a845e865b0cfc00285ef065a08b2107c357041d25e6095897888ff013423f4b3983ca07646744a8b82ae2ce24b2c2c100660afa4a3c3570db1240e2a28541128d188e1b3862291f714ec311468986ca23ea22bc5550d11064e22c8192851f0a3c22b473182aa1cc2470ca0b02c911ee29d8de700da11ea40dc36715151ffe34e8c788d1315ac34485550ad61ffa344c17f0ff90a3615b828c85730264009428d9c3e0ae20c9c28d032516962b8881a88fb052408442b98572124a22bc68908ad0af6288848d057a122a066c009000e033223ac47d08e90e5e2d283970b4a21ba1d2c599074920b626684d111c10ace1598902904f0ce419582c684c3209c4b28261105a25524b2c98712ca09b441e482784ee209a5c1c5790ae21a42072c09d01c920b612b825b105920a62aa8e770ffe06144044827904e20c4135882884ef09c41328277129d2de6180880692df00344b748378bee0d5c626482784b2097c413426184c2095c41b4b758a6a1c5a51ac549025a05ba21ac43514692dc604086dc95df141c75a8ece938f08b40188dae835b14440d68eb3080d23163408aee90eb3acc5fc81608cf321d4462459f8b3e1a4a14dc29b0cf2271a14dc68105352db629a8166852f0c441898296953b13640d9859b0805280e0048a9c9387004400780cc8a430d442908c948e1b1c3472146d78aa2280a14dc67f138508461a7821105420a6c36b4b6984763392155c34705552d862f9865896bb00c411342d5869a1b6a119c23305a92d660ff834f0e011cce1af873296ab3c3c790812696a30db43994b4d9b461d4a14ec7510e020a7410d4b499bc2179473c40df86d6037a59ec36b06851b1634e84c90d89277663b885889db08fc393875b09da1c021f8c5310a260fc424946798d06277222fc45f0cf12ce6367829506852cd61bd8e94965f0d4c3a94b2b834602940994b2786fe2c8e1ae839496370df474a439186f60c441c841418706050258bc37f05b52c4618880668daf1e143fc86d6961b165c7004a07940e1fd2584c29106852c162ca81b0960304347834afd8ae21a4a406c03510192bce2c8869295df149c6d64aeb8a061012573c36705760e4a571c37d05b5298634e8d18815b2b5c53080ac95bf0d2410e4adb84a6093c0278e6a95af003400380ac95a71a9c6a64ac786ce1a34299862280bb0e1402e80cb008e05c2561c35b1cc52afe103809119591f9e1fd86188eef1ddc3f34abd80a6094255bc5770c292ace09e813700252aa655080530499266636789989543094c12685c103a52a7600380d085770aec28348258a720d9441249fb8492124a30ec84106ca054c29c862d0c3a27ec41f484b8d36130a36ec357043a3ab436e47318516212a192c73106492a661ab8cca95270dfc6d541418aa205040bc4a8f8b861a92250c69d08a6132409684a085770aec7874a8b8a763c3c15d8622855f0114024824c84430d8c157822094ab))) (q (ReplayFast.packedGroup 6 0x1ab22c5c58b042619cc5fe486b8b160a841c485f90335203e2e885cd12592036406880f10d60f2c638816d184921ae637816d1845203e1df83c118552036406816d1852309c1e18c20901b31d463683c318e519de033838f06c21bba0f3c52d0ced07860f38ad503c22bfa0f3c1df03ce2b623e3c50509fa32523a5c74b17711de611887c68b8b3b1c3bc45b58d5e1aec5cb87eb170916563688341066e18a406a85c1049915ae2e0863289ff28743578a1e88af012460082e501ea0e5e5508966851b1b3c2e28e3c825f00c409741eb97721abc5e740578d9a015a0eec5610d9a198c37741b18ad6115c4074035986207ac1a0832f004e00d458281ab101a06c42cd81dd16e626f403280f7045907760f58035101a009c5828c3103ba30e407b806483bb26f465640359a22011461880350da21b3c51989bd03ba2dac51e8b730b2a15f42da886a83bb344452180d9186200d451989bd16a6011c024804503d61b44367850509fa142c65684ff0b2a08342be8397124a18d4528828d03b929462b881b91c6d07762b889bd066e0d041268505067a142c1768c5b07722d5c5468b03037216d426181dc948707ac0324a33806a344461881eb0a22387c0328925866e0d040228049049a0cbc67880d5072e2dac51e886b88262dea1cbc3370682093406a83971482103c528439781aa10542088b90806b0cdc68880450a0a011c0bc8049186207ac1a0832f00ca03dc4358397077a00d44928511028e08b2492c3370682093456e8a39160608d40ef8924806b07ac01a8a8c872f30c468880450092011c0f5806501ee0d041978397153613fc423822c872f21ac36886cf072e2bb451585950afa16d420a8af4872f21ac19b8341049a1b443678505067a142c5198a49145e16542be85b70b6a0bdc2618a53072e2942519c6d10d9e05b4519823504762c4c58e8595148528ce19b8341049a0cdc2828179127521ae19b8341049a14140bc8a3d15c22a44583823502da21aa512c337067a0bdc0ee8aa3082a28920eecd19145628cc0ee8a529a33346456c8af915ea127c1688239137d346620a8b3f179207760ee849f12f1344601381eb00c533a65b98cad96ae0ee45c44c63859a0e244bb4c5b97122c2c5988ae5195a16d40ee84c11721315e48580f500ed31361e583bf16e52d4e5a98c4d16de0ee45c24c4d878a0eec5b54b5396962d3c1df8b52987307ac1a0832f035606c42cd822c986307ac013804b00c52f365e486af178900d601a8510968703645c28ba501ea29145878ae915ef18f40ef803b09812a9611c898e951f1b3c2e18e1294db0cbc19b8a698ac20e3c35549cf8c8a18ec58e47eb8d9e1faa4cec6af15ed261e3688632907b1b3c54747eb8b8612b435144f597222dac45b8a40806b00d41a0832f09e91f1e3688c628ef31b441a083370b7e22dc12686328d5b18e426044f589ea2674116459f89621a8a240c4810d210e5e169849f0fd50b0e19783370d9a0e3c37841f78d9e29d20f5c1d703d607cc0fb859f072e31f416145db907a2d4c1e38b8485870b0c19e833705da141428584bb0d4d168659983c316590b0e013832f067a05343e385a10bb63b1424182c303661ab44c38b2c8d5b05343e384831d8a16a419e833705da0d0419783c10d4e125c3bc8b3b166217bc35647798d7a2bdc53e877915491f1e2d4833d066e0bb43e383bd151a2b7459486cf0d9a1af435286a716c615c424b86910ef2121453447c78b520cf419b82ed0d9e1b345968ae115221a9c24b877914da1af43528b7d0ae21ade2428690872f07dc0f983970f8e2d0c5e689cf0d6e2cb24e7c3bd139d2f365bf83bd16c92d0e7628b4196822d0c35e8bcc96831adc5a049878d7a2df23e3c7c718722dba1cbc59f0a0a142c1cb84bd196520f61e483cb169d1fae11b89be872f167c0fb81f3065e141419b84fd107a0e3c0ba8c31078e273c2d08e45130e0594025839707621d143f54c31972e283635b8b30939f2d944d0c6b71651261e2d08edc907b012c013805f03e607dc1978337071e20f422386ab0e9520f61978337071e1b34378874b968e1adc5e8459f8b3e01543a5474998721d223a5c1f30b3e12dc0fb87490b3e07cc25b8c3903ed167e0fb81f303d6075c282850b0b3e20f42d08c4d130e12e42de89a10e962dbc1e58b6a8e970f0c3a58b0e934307ac19b802703e607dc0eb859f107a16841d48047065e13f4059838f02ce017c4d0844313830e5c4794987804e167c41e85db1c7612c42418986907b0cbc19b833d0ef612c4177838f13820ef45968b0715c220f45bf49c1865e0cdc1c7833d05de2d9456e8b29160620f61678c5a8b3f009c19b833d0b3e0bbc054883d1c7605244c389a1137b26f41e083c7169526f65b583bd169d2686282833701ea36aa4c3c02706820cbc19e85a107523b1416181b319e2027c11685ef028e261c1e08b970d6e2cea4c3c32f067a0b0c19b82ef165a2c1c5708b7f14da2df45b582cf054619144e0483d867a0cdc1778341065e1dec2d087c7165a2c1c5708b7f16de0b3c1e58b6b028e02cc1c78b77045a28141c4821713411f1e1e1874998622cca2cfc59f0ef631343a48b0707862c3a3bdc77b077a0f0c5a9477b96de0f245a547498ae216f43a4874b86820cdc127832f077a0f0c1e08ae916662e145d28b53046e) (q (ReplayFast.packedGroup 6 0x36425e8605081e171c23486650caa0ee4572466587722e4232ac043098208541dc8b8c881f2c2c2078b1c8c0b00d41978337067a04d47628ef1058e0bdc18b45c783b22b942078af4897b00d4565840f0005127e00b81b5037a07e42858505097200d41a0832f066e177c32b865d0cc6093c11484bd093e2b941df8ae8897b2c3c1df8b0a893f127c25e8591046e0eb44b44591806a2b2c10a8bbc897b00d40ec8ac1077e000a24fc03505d207645608acb159e126411b898a85d30eb44ad41bd83f206ee570803515720d0419783370bbe2c1c32b865d03b2093c5bd822916ee06e611b8215129d06d601a83410a1e0cbc28284fd0a1616dc0fb840105d212ec0ee81b515722b845b581f9044a3bcc201822916ee2c1c5a583dd042a07644ab41b583ba07dc16585b7037606f439287470e7a07e40ee82250bbe3bcc32b81b5037211a41dc8655171911a65a7840f16bd06f657283b915ba07e44ac41bb83ba075c77981b50372076457283b915b906e601a800307722ad20dacb0307722c2a00bc017170211a45b381b507762eaa0dac1bb177206d423481b91b52075c00b803515a213f42858b2503b22bec2dd81bd1d82124c26e44698372075c0dd8bb9006a2b4477985bb15f6076459241b9836a06ec5dc81f903762ee40da8017170211a42c985050a1606e45e88ef1154e130c24f897e88d300d45688341065e2d9c1dc81f91736211c5928229178608544b044018d9e16dc35141bd8a0a142c16e828d098506ee00b8b8103760f0c5d541bb802e2e0401a8ad10b06172c0da83410d9e0cbc36681bb037a0a3457d83bd07822d9c5cd8ec5028e2f3c5928bc30452190410a84691baa0b2c39287470e7a10040cd8a7f0d021a0c24189b088d300d45688b25178608541a0832f04522bec19b8bcb049e1994172c237131d06f60de8bd083d70b94032833112ce2a8475f41bd802e2e042e583bd03d62d9a0ddc03515a207945924017806a2b4400b81bb1772076c0de41bb802e36a453f81d7006a2b4419784fd067a142c2dc8ec1179e0b1c1528ef316ce124c23489c4802f06d400b81bb177216e40fc8ef28377005c0dd8bab18fa2f442e581eb9d8a07aa200c03515a2007436786cd033e00dc14c8e9f179d005e5b3803515a2005c5dc83c71736012c2008bcb0502288403485c715f62c9431e8495846e039c40e428181ee304200bc5b916ce06d401a8ad1065e13f419e850b009607e42af8ec114fe0b1c5e78493002d06ee63e85050a1613140dd8b67050212f41e48caf17710a0663e8bd10d6a30d45dc41bb98fa06ec2dc828117a106ee63e8bd103760a0635a8bb883771b4436781ba837b3b1c57d41b5968e00d456883410a0a0cdc19e850b164a078c0da80450092012c0238a57049a2bec5c08aa705da08d4166828117a2130c24f89be836b2d1c0da81bd0b22125401a8ad1164a078c19784fd0d9a0cf4285849d179e0b042cf858903e2157c4b984931c91167e3678337067a0bbc17685b70b3d127601a86cf065e1b3419e849c8b2300d456886cf0d9a0a641508af3179d12560de81b5006a0cbc36786cd067a125424ec5910d6e2bca24ac1f717a22d1c3598bce859f25ac180896c837b2ee40da874b029a2e040de8ec5077a2d9a0decbb9168e1af45e741b5836a2bec7638bab17021b4436783c307762ee45b385bb0377164c2be41b5975600d45688b47164a078c0dd8aa7036a2e0439b87470e7a0b3a0dac337067a06d4176883d154e06d45d5803515a22d1c59281e30a0a142c5e884bd093a38940fd897883772eac5a381bb096e06f20ddcb47164a2eac0dd87470e7a00d456881e317020b3e01a8ad1077e0f0c1dd8b9b17722d9c24a814714421c845e14281806a1b3c4b18a750c0906f635c8bd0837700d456881e30da206ec5c08043037a0a047328231179631545e841bb806a2b440f184b717a216c41678a3303761de45e54da9964a075c01a8ad103b2287c57d4d97820636fc1938164903b0794109881c8573023415c4739812a1ce26a6c025002602240904d498b36286a69ac86902fe2142697c7ad0f3534ae06383851bfd1ea61c287a89a4f15445824ce39e1e3abc2834c1d8bde1ef25b4cc1d16d234a260dc37d1bb508ee60d8ce30476349a68cc09b044d1cce37787329a231e442668d469a0300d40018215161532b61a08cac821f0d7408746b78d6e0afa675cd351a560ef46974cdb9a1a34041de8d0491430d6c4504c8d99b6077c6464ccd842a21aa582c0c7160932ee19582e504992a860638aa09973141c2428f0e995b00d4114410f9802043c38e4c95806a0d041978228882f0eb420b4c758ab233343e046078c0e3b3a639c53109250e4e186839298df108c65d4c078d0636f243fc87f180d18262118cb88a6714cc37486091be931b6189806698730db40b448a1861a22823bec5390ef930c633f8c29869a38123ddc3531b8a33720d7c1af0f75309e21087c4984b07940ec8cea8f4b0dfc3d24c238d9a1bc2610c0b9183130061be8e4e970b0f5c1cf4b538a5e159232ac2150ca92c161c28daa87cb149c1f289008c8f1f6c3234a9184c637223dac67f0f692a361ad839494a711a41cf4a518c7a1302521c5e50bd2094a30bc5710aee185a519c2cf046e06ea50fc0490abd24b61af8cb4924b0d7c1fe4673842e) (ReplayFast.packedGroup 6 0x66e10b804b0092123c0ec8341066e01141268505008e018428580590336121c25d894f05d208d451e419b80b2085c0ec834100920cdc022824d0096011c0148061006a1b44197833d1da608ac31985710b7a0eac17b8483058e0c5a0a2c017009e008410b802900c20b940a281d703da0a1402f848f04560f845c48baf16e6161c0cd841114910f8600b804f0042018410b82e5028a075c0f682850052017c247822b06820cdc2c1819b049a0b2411a888d02d208541e08b76859329041e08a3c8337036476280290da2143c27e80f10812022c1d483a70ae2120c0cd873f0eca261c11884a304fd066e5fe819b143a0a944f8422b86820cdc3668667049e1bc41c384b907c20b24078822a89732e245d78b7317660854321827c891f2bb457083c115c90a1610b82e5090e00a40a2805f01b207b40eb850f0d9e141427e86cd0a16158c3e3838706221bbc31a86671baa12e414287630e7a123c711814908262a4c0788408891f13f42828563090e00a4030850f065e0cdc0ba848f0812059c1d48d350afe19e45fe89f2891f141419b817509fa158c01480610da20d04078824d101a18cc2b883a9013a34d449a448782d208546268ba2882713f4285848e85cb00a4172806287bb2b941e58ae885cb085c0308341066e07b41ee8b89175e2bb410a8643082622dc3338bb3049e0b92209cb89175e190c10a8aed06820cdc524824d046a263c175866687bb07b41ee8ae507962ba43f58ec5133a2be21eec21703da00a40308341066e0f7412682eb07c3199c16483e108d2263c2c8821508262932234c50f0a0a13f428582351e690f860b48b91154a29021eec341066e22dc333824f0ada08ac164c9cf0c822e32115c50f09fa102404589ab131e08dc5de8b9107c2286210bc0350a1e141427e850b033b000c562819d18be0f2c56087eb1d8a2b3c3578acc833b00d41e0800282d334045c6408b806a022c10b8ac8811708541098a1480c300d41a0832f044e09246564021809e022c5c48b5702d20d041978035044e0834562858d0042018457681d9033a1cec31783b916e600d456281d90046012c02f80f1149204c41e285b1173e1fac5db4169809e022c5ab8b89006a2b140b480170a1e141419b84fd0d9a0ee41e28b73173e012c11582c907ba11a4372817501a603c4508840518b911a628784fd0d9a1694482840487bb2ecc5c4841314910b263298b4884570d0419b819f0592094a0cfc341066e22dc706408b82d2005c0458035000607941648b9107ba18f45a7858d00420cdc19e89bd0bb61fac02584690e32067c50482990046017c03180d901e207b45208ae51966205c2578387045511a601a80030b1a008436886cf0d9a1d0c70e85b51726165c348861b08c62e121eec63d006a000c0f28b4f00420d04197820d044e121c39f8765137a008c025806100be2b9406c823704fd0b2632982c9006a0d04287832f09fa1b341ee408b82d2005c1e3808a87bb10145a242c9859224142ca42c9808a1652045c645006a2ad4045821314020b240118add0d9a26f42ed804b0fd6017c5b280d901e228e440b83870d561abc5b183b31966135c5c142c9806a2ad404582131402008c0dac1ed01f9022e1a0832f006a06d4113802301162d7c0308add07822d2c025805f01b203c457b8a3880c3008c19e850b03da287c024806106620424717408b86820cbc01a82270046142c32980d5059217040f6878f143e0124030808b196d0b261a08337049a22dc4de41b5806a2ad40f286450da20d0419b89bd01da06d42df8653116e257c31581ef83da09320dacec716be00d455a8341066e2b74127823715ee20c440e8a3901e228020b4c04f002e05a40da857116ae01a44de41b596ae00d455a81e516b608542c38b4f0c8a1b3c36689bd0bb606d45b1804b0d221a4c076829903361cfc3b28285070e1aac37884d71876199a0dac9bd0bb61fac3578b6482d3013c0b484fd0a1e100c0f781b50b4e0f1c4de85db0fd62e5a0f7c03506820cbc114804f158a11a45c441b58b0a13f42878403006a0d0419782290c820ef41e389bd0006340401081e5090e012c39d873f0c5e1f440da83e314123b0c0118a4100c604c40f68ae4836b34044ab8eff03da13d40988ae482d32e341e38bae809f005c01a86d106821b3c19781b50b7607bc146857d0bbe0894760857f0b26195c33182290b8e15bc02784fd0a1e100c1648b4f16b63b0c0b483e114010b2627e850f08061b3c368857d0afe0a341648b8d17262e5c3378b910bc616b437d87cd0f263b0c50442c987720f741648b7687bb013c1ee8169806a0cbc27e850b0abe3b0c24981690c0a085410bc21713ed181601a833d065e0b1c366890d135226b472589968adf00d45858aaf163a2c645818b1f164200842f183dd0b5a19bc2b78e1d14a6287c53145c7836a07bc00b85df0682195c19b825300923cf20dac18f0369127e331899a837313f42878403067a0cdc17b81b915ca2bc456e8469842a0f744d741b983b211a40dc803f05a62e5c00f8bc901da085435641b983b22a8c0dc8a9e88d3258c4a982370b2106f627e850f08060cf419b82f7006a1b3456a8b0b16322abc58e8b2116062a1c58f85af0bc60f7401082d30cde27442b7867f172906d600b81b5037a127c0ee81f90bbe18d432b865d1d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x84c1ef89a4806f2e245ab8b370a0a0cdc19e8a491b5602141e286a9173e12b42578bb705e22a6c168874080672c4c59b8389066e0cbc1c78035158a0cf403080330582265401d8215006d00f601a8b37005e07ec024832f066e0e3c5898389006a2b1414f8a77004a0a64282833700be00ec0788a491b56353407f8a9b02da21ba01dcb13071200d45628341065e00e6508822704262242017c039005e2d5a01cc035158a2cdc58981e3065e0cf401d8965007100ee01a8ac505420a7c5da803314ed00be0178b73065e0cdc1cd83bb010a29a45cf402f806a2b1459b8b1303c60cbc19b833d007600bc14f8a7717622a6c763838f15da0bb4631403b809600d4197833d0abe0afa017c035158a2cdc58981e30d9e0cdc19e8ec7005e2bb459b8337067a2edc177840a80732c4c01a8ac500c2254410a8213007100be25b85c305da1a9200cc93f0be62502000c017009e0004017801916e62c4c01d80f5008a00d456280650502017c0eb81ed142200240148aed04262d5c2d98043097d00ee5898b73006a2b141a0832f0a0a0cdc27e86cd149200f401d805701ee284411381671b56084c0a38561088e110c5cf861907762ebc5ab808715da09340cd86ad01aa2eca02bcb130076292401a8ac506820cbc19b806503da2bb4126823500ae011c1408a11044e3cba02bca490a0a0cdc54d81790c0500ee0708a48803300bc027800100ae292400c80e116250066017804f0002015c52485c5176600d4562841d06820cdc5898ec7049e066c10b8aed003203dc4224019962616bc09887470e7a1c4401d8035158a0d0419786cd1422089c00c806b0426033c339895d079e020c1f2899080af067c05e4039942200de1248bae805f00e400b80010b8a00dc01781b10c6a015c05941b186820cdc2e2824f009600d41a0832f0a0a0cdc27e86cd0502089c0b380bd1b5606c40f58e6f0de2111c60441eb8dda3614743881083630d041978035044e1b3437781470cc2022a05ec04b0179051e69a8898816718f43208ba5177a0f240a38b5e8073005c000802f066a00dc01c803506820cdc0f5827f07860b2412780b315f22b3c5d48bc905d2010c11b85610c7a29444c6818d04f902ce00b800103d600bc01b8039066a09fc1e182c9077a107436782e50d4a1a9c2b880b309621dec1468b43008e302a059c341066e093c282850b02ea12ec02b85610c6a1984355838709c20e5c0d8827d011603dc05980d3082a28e20d8c32f09fa06c456e4397865e13f45af81b18052120c1d48165088a06c2172c017000207ac017803700720cd413f83c30592107417280570ac21aac18880170cc2019407b808b10f90b961a08337049e0f0c574828d072e2e92164c6cf0a0a142c32d8057175237547398ef484ff1b3c282850b16fe09fc32d8dd51dea015c739427f85922b841a08337076907ae00b8001005e0cd401b8341066e07ac13f82c905ca196c1dac24f16f60e5e11b899285cb015c35a8b6e859300d455c86cd042a084c5bb8a050cc21f9a13fc69b005e000420e80170a0a142c1e1827f05ca0a3601a8ac1042a0b2213fc3c3002e0004017803703d60cd42d48039006a0a3456086af04fd0a3600b8001005e00dc0f58335007200d402b85610c6a196c355828d070e09f45654335865e32b4030866100ae1dea174c41d0a0a142c10a82c905cb015c2b0866109be022c261804705010b26601877a851b0ef41e18017000200bc01b81eb0b5200e42e686af04fe015c2b0865b0d560e1c13e8bc5028a2d7a13fc50f065e141427e850b0ef62e9c014859d0066104c059816514e60f5c19a801d175a039c0ae8a4501ea20620f5cae107860ef45748add028a267201cc03503ca077c55540378002005c0f6806503da142c01b8087051a1b441a08505066e03d40f5827f0072130c3bd856109bd09fe12981cd11e107ae0248341066e0e5a01bc04903da0d0419b81ea805f000400b8341066e00dc56a81ed009207ac27e850b0a0a07b4024890b0a1e287c7088a6300ca2a1c024890b13fa03d45178cc9005d021e0f68a1f00920d042878337067a142c0148abb08ae315c3fd4037833a076c2d580870d9a0b2413f86ef0cb6198458e8b190bc60b9458784df09c20ba458383bd160605142418b1f14c600dc39d86fb0cfa23e2174c1db00961fac257828116422a1c4fe863107690b9636683c307921ad435d8b0716062c8458f883d061a3a82164c6ab04ff158458783c30d6a2c1c63e8b20833b00d45574087806a160c5574001809e00045898001009e021c58583cb161d021e5858021078e021a0a2c6cf0d9a1674240408796061fac7628e50810b26f4674402196262c2c1e08b068003013c00b86d10d9a00840308029028a16641248e17105e18541eb86350ca606d4287850509fa142c0008a1114120a141e583350fd63b1427f4001806a143c28284fd0a160b240ce819b0032084c0438b8915da03ac11b84c104fe00040428762810f084c00c87190e7e1c4c24a8ae507ba03ac241808702ba297a164cbb317220f2c1e08ba516f61fac7628bcc850b284450483c11409085e11c84691455066e0f281d915d9051600b804f0042085c03083410a0a0cdc0a280490096011c022848f02f209340cd822b046a0a140b4821508222dda142c831016e24c2115c2c91491) (q (ReplayFast.packedGroup 6 0x10b428c8da685670d5c76685f719ad0aae28c8d4719b90a96182834d0cb238d418f8cce85430c14614429f8a2200c4248429d8cd617943364293804e07ea146c5190d021f8c3c8428586da23ea027c17302e213dc027427f87ea0fac239851284fb002c003814a84ef055c717832c81070e04100824d03961b341b580831c5e055c584408386d61b341c08201065a0a4c041422b84ba08aa010c3f3004108661a7829c84230864108426195021c3a124c1a707ed083e365820e815b25bc056423986ca238211bc27316c108861ac8b00806b00d411042358a8e288a115c357144d085e01a82b2842b027c51f41bd837a30cc11a8cf283ef1b3459e41eb86d234620f1c0f1044d07660ec81e519dd078617d82890555077e0ff86210fde1ee20d8c4430361077629d8c38837b187c5b48239046e304a0ddcc8903be334a0dcc7f50ff21d543858adf06420e2a0d8c52b11a1067e2118d7c833716e475c416989a21ed20a3c42d085e20420a2c555085a1d3446d413193fe094a07fc37f08d503f609682ff0d3a0ddc6d840f78d96147c3c040e18a9e00ba067c3850fe102f61c280c702e102ce07f816480d70e14035408b84b2390a042c35f0a5e25c40428164810f36ac54083fc810b2eec02b865e80e308040384083840237fc038c24d1b9a3524113406b8a9e1fc4488817480c31a0418283da80af01b4015891080ab36ac027c32702cd010e296854f06da05944b88f210fe205d40368910807b01441d84037880e1364001402f8a56110c2b340218bce01c41ea40178dce32e46dc4001802e00040178037004229b401e8055007a0cdc19e82ed151e010c0a2804f172e0f1c5b2404f809e0f1c506404f828a2682021c03d066e0cf41768a8f168100f601a833d065e172c0428ec50d9e0cdc0fd838f1de21aac1768b410d4a1a9c2b887451c8900ee01185a2804300ec00b8001005e00dc197833714d2172c763808500523b1401082c30c6a012401a803d00860364078828500c6075c02b83c1165a2ae40278b7c80af00d459880031726013e109886a808700a428283371c7632f201ec029009200f4333824901f2017a01ec6d10ad500ee00b8001006e00bc53685cb1d8e0214014804905861b44367803b0496199c2cc857d038e018a01dcec7066e172c0428ec500420b0c31a80350682094c11586530072075c070803b07822cc40018b9302d221aa01dc035165a2ae45be8ccd16ed00e601480fc806f00dc017800100721b3c282850b0fc21d2201ccec7006f000401a802f0b9607ec00b804f00762ec40238337065e0e3c0f08043006e00e41c486c1161d00de01a833d065e0afc19b84fd0d9a142c4bb896d05de00dc01e4043865e00d419e8001057e0cdc1c7802f00ae010c4b64057860200e65998aff07960f2401c8b3100522aec222841280770cdc197838f006a172c0fd81e10682141419e82ed02ea015c0358b3315fe2b6454485a107960f2401f804b16622ca4485865b0cc2020c0308b3b0076093c59f82770d5901ae035838901060f741668a9707962a52041c03506820cbc19b865b0cc2093c114826112aa03dc01d406b95aa0b3454340578a0a13f44bb8927030a06044bd882b088e158a021c0430079013e00082c3002d010e36784fd0d9a142c34986950b3a123201bc6951d421232017c02f0002005c01a832f066e0cf41c78037058212740214037802e0004017804f066e0cbc1c780350da20d0436786cd15e600dc02b81dd18461974114806b010e15f42ea83310046020a043c4fd0a1e100c01a8341065e08a431a87d3008e142c2e985bb0abe0cc403281650926008c06c803b18b6107c302406b8da21b3c2c980871de100e61c48b28806f005c0008337065e0e3c02183370d9a1b3c00b8af30002013c197838f0da2308c37980370072164c01483ab0b12292c03580878ba615f2035cc230cae32bc2008341066e093c2cf8063037601145128aff0d320b3a01cc017066e0004197838f1846063c03585b70b7600e2035c0170002013c0ee8337065e0e3c611865d09fa143c2018657031e1b3c01a834104521b4419e857d0baa01ac17680491e7a094c76180838076223a035c6cf0da215f42ea81f714ba00e201bc337065e0e3c6118135006e167c0fb818f00730d0419b8657049e19740ee8035065e08a436686cf15e61b44035857d0ba606ec25e81b9007101ae32b81dd06820cdc1278035065e1974114857f0baa06f40dd81b90979013e19b832f071e00d41a0850f0d9e141427e86cd0a160a64579803d004a013c02b8135006e077461186f30b3e195c32e81f7049e08a4201806b01060034007804b008a048426180e313de01640dc4083807a009436886cf00c6174c2ea857c80d7009402380ff02961d140934057866e0cbc1c78042809f00d457f8aaf05422c7a021c50509fa1b3437886ab0cc6158a01ec035007a2ac456682a314b500f672682a1054a2992019c58f006500ee01a808b155e27f410c8b188073103c5834037809207c42af40338cba1852017c001002e00f40178035067a0cbc15f8b13166e0cdc1c78389116100be01e8035005e07ec5898b3707120cdc197838f004a012401a8ac50682017c0198037050200e201bcb5716262cdc1c48337065e0e3c01a8ac50682143c27e8b89006e03c45088227080a) (ReplayFast.packedGroup 6 0x7ac4e38bf68c7b0d7c6fd837b00ce379c31cce7b062e016439c45a58b4a049a0d1c1a30bc50b965f88d0b05ca354231bc89b1d9a23d2318c5f10bea2272317c39d11d118960cf861b8c4222b2307c4370872204222ac42308a9171e2e3893c8987148c26145f9884217e22dac6430b6917561b485d487570dec1d5438987060e22196c0d9024100e60f68038842f0c4c34a42118e3a08041be832d06ba085a0efc25d03bd083e365821083730c1410740db869206e200ec01d01b518360a9860e89a30dc41b9893881e7109c07943d58be20b52102c203040a0f5222ec2591135115631085f508b90cd646588bd11d2227c342828906d2026c77b8dac83bb382466e408b8692022a079c8d7030a21ec46b818d0c0a155478d81dd09a204640a183150de634e4079860d066903ce2a8845502e620cc06180f30815183634a8d4b0d0219fc45a44d18242200c40388011016204c180846e866b1a542aa88bb11ce1a0c26884e11a7d07762aa881503ba0cd2302c8d70c07062c432446f869a11ba2d0c1111be20ac219bc357036709743ee41738a6a154419b809500a904662a8846902320254044822f027e05ca08cc55108d20464027813f045e06ca240c359169a1e8a08cc3650232058222ec25d0c950cd62a886cd1d9e14ec6f38f2100420cd424041dd8aa2054c37986ab0a760db46f38f0f1e4212040898e7b066a11740108396836736ac19985a100a900c66af8d73077a354a016c1b3006200b40ee402783f6009c02f41419dfa05022edc6511b01076e0ed80028283050454285da8bff0754345800686770cec10081e9038a388441d858915163a6a246c531074212320dec1bd16d116c634f86a10b6117e62a18d7c83b72ce466f81db1a19179e100835d1d0a300432981e9045117963058e8e842f085c11345b185c216c22f1c37f1e360c5c1c745db8282293c24945d59cf616222e5c029004a12320ddc1bb192e33840ed8d148b8f02dc05c893a8b8b339468f81db19411706501837f0aa205540ba8b8b00ea12aa2ddc6370b6a35c431e8d788b6b18e43208d728b67055c70a429d8a32145c46e41278cd60a7431940cd93860334093459b845a166c11345b1945a15f2284c4f90a11168e34785a28b5f0e8c05284068ae72de440443978ae60a120a1c143072e22fa0a1c3970b5d04ee0a1813b002516be18288ae8b5b108440545ab85160bda2d4c67f08d9169e46582fb1179168e1d08b8e8b4313ec03b445d802211746284589811e16222cfc4d111d1166628a859885230a440fb459d8aa20e146d58175027227fa2ccc51713b5048640a812109ff060c43d42b18a86108477641218aa216541b48121070a08046d58175019204fc0508b5d02c104862ca85970aa20dfc0ba81390f4a048415884fe82430dfc540836901a2283c004812117ed0ac62a8837f02ea04e454081551212399c5078ded17ee13f415845978dc620522cace8b1029001e0078007024d040600881010df116461c280428297052c12645898142004a2c3c6211d51161630686010af9160e2a180b90c42067a2bfc37d0adf1bbc6fd456d8aea207a2b5c3590a4e17c450387528acb0e741f3451186020c2a287c5cf1b39142e0518dee89ff0dfc41a44f389e61dfa27ac4f713d901ae297806a89d30df41ae82011df61c72272c35b1969130e2f88a82843b07fc12d821c89831c7c37f8bda897f0d9425c42498c4202e438142199b461b2c16a8e4109d20862098c20106d20e140aa81a71332295431282530262032c0648a1709fa08e20d0c363049206842ff883a857f0d5c15f44bd9bde18b473d80911566104a119c23317f50a8634082a0839f3bf40e78053198912ee2a783dd0dce338a25cc52f12e20594015806d87060e2403687f0896f3c3c02b8de6895b31dc3de44a786f60c4441a42338e561cb43808773046510f621e8a6e853f14ac22082d882970414029814a835706ac630829e8947189456d449d8dda24b224ac62106f23a92243c37f0aa2121c3d244938aa204fc0bc40a38122028c00943378aa2115429a815302e636ac02a813f066e3aea240c551045e05cc24080548923115429a868d158e04744fd8688891f15443d2837f1bce3c3c243c05702e91206044813e88f7150c613446f9d9a0964386446988ba04e40898cbe88af129c2578174882b10b42ac404f809e08be061822e88270e144ff81708823103c1c1853502e236ac09b85030e720bd4205440f818623f2205ce030f9d0f8606183e0810f0d7c1bf808688072acc054440186fe0b4466340ab836e02aa1fbc4431ce1037e37580de87eb153437683f38882159a1f5c3d10af90f9629686eb0ac90f8605f8e030ef90f7e29584411ce101ae1b486e1011e0594050806a87bb14b4373856487af099c1a684230c421f721e5c2651c850f263768b22878b153c297856685e70bcc1f343b58be224021d5c35b1a750ea623784e508e106ee61281ba87370da404d8dcc872f0c0417f88b085eb1ce417a80768713153c559817486d70e041888f14866b054c6cb8512865f0db423d412180260484093808f16d90bb6063825085d3191c3fa41bf8b2e179c2be403f807e06fa172c95d042617e2168c4f702e90b3e0ae8bdc859b146426a8543084e31d2164c54f058714b42238eb085830d9407242bf8be6))) (q (ReplayFast.packedGroup 6 0x59c5ed8365021622e434083050559018636988d3069a0dcc76687f90e16152c3f687290a5e054429186731d560e2c262826b110e016408988b90c7a01840dc88c70d360a1c1c081c305ee04ac0b780b501f2093439c832b0165134646b866f0da618c444f82730a460f5433687f487af1174118852307ae234c44d88770cb613442fb82d585420b5445c87f506ca1d54475897087af0f5c44886899d9a1fd43ed84548cdf19bc46f467d9d3a204233cce811029159628e83cf083e1592339c305061222e42cd88868cdf23e443d88f711ae227c1b9817d10ca379c03c85f504e619bc45e884111d2147430487990fb210d2337c3490bea09cc182838b0f1a19b63ed843488bb19b422e88d28cdb099c12e88908ccb2124045465b91a605f44304641860e3b5220bc547079e107c20b463d86e6054414481b88c73108c2a582b68b831bb459343e58b820f92319c85110a61ff43e588628c2f0c443b345ff8a9a23ba1aac89f11f222f4432835511d117ee6ae88f88bf3111c07c83af80b602fc1c4403d807a0eba1d2c3a51c5619b22f3c6e71d9a23e22cdc05902270d9441f81130e72059a0fbc6e7088e005c16185690a9a13720a5c14b03ed15be3758cd08aa309cc13d8800807b00f42a8429184020e0414845518b7e3b1c128453d8612222a03ec53d00fe01f4428453d8ffa020440044ff810a21ea087c10f1d0910461b28804851b1a74146440b8dd218f210dc6cd1b26086a1fec6e916a10e4e1ad8392812b103c20880bf07fa102c7018329012a1ce45598dca87b31fb41ec87f289670dd416b4491818e2c1420780bd09ee140c09b82f5047111e62aa873286470c8c3e14449818e0ac2181c37b06050cd64b78449016107a6063837f06ba080438e8e8518020cd46ec8dd7143607a441d44758d9a086e6f38f210436022455980bc85630e0c6d5817109ee0ac2232c0c7160a02f427b82b10152331a19ac0c7155202f2158c40f082204dc39c87d5004a058a10dcde701123c3c1b6853b02a60e0c20787391c0608e408085fb072d074e05e8b050a0a031c1c28155164e1c746008dff09d2179c029862703a5021e04388de8243066410d408785620cd404381210b3a20540c48a1310ca3c8447c41218242227a19bc8091426235219ac2b10aa22c1404342b190f6061446b82e5010e0cdc15885450a2e19546c98de700f2227c47b84370bea0cd43cc87bc866b23dc6c9889f0f821f642ac8e750b3e222c2538334844b185c1124337830a235c043837d056215542b7865485630b940c2808705622b8c46b42b1830a235c210808708ca151432a83370562227c47c859f0f890cde1be8dfb06be145c2aa8c0d094e21d423a8479117622240cc80030cb6198c26a85d119a6138416380c5066d11e626a87c488eb22744478f0b0fee1edc25a4465830a021c46b809b0ca9116e05a861f1e3107360e681c7062d0eae08d8115073703040628012838b0714128433b8702094478f81cb1c050cde0e58250866b0df441a8491062e0cb602c82c686471f6c73a43039bf6364c377409b8402026c320837d106a37ec1af839b0676194c60d42c786be2e7473d87388137026c10842b186fa20d40f5c35f108218e45ce41dd886e1f12058c0f9004602c209cc37503bd03ce5c3855881af10dc0f587571db1021e46f88ad01ae03cc09c82b1091e1e9405a88f711f2021c09082c6810f154404388e9091e23e408c88bd0c4207742fc42b181ae23dc21b887b0a8a0b9409c82b11b26227c15bc25d03fe0de41e786210ebd0ac606b88f7086e23e415882b3913e188419b42b191f2035c47b887b05ca04e45ba88e90be210dc2a28517017618943d187070f32368c3e18dd11c7e11942ac41eb8a2e1edc3cf8322837b3c3c366835f02a60dec1d585b316a904e606b80f30caa23dc31085430f4a02d40cf87070f8610dc28b84b481af035c456412f90aa05fc43640d781e604bc58b82e501e604bc37482db00ce0dec32a8ecf0a0e3c3c6f382bb0bf6022431e86970bfe001c31980d7037904be09780f303d60ac409c889f056e23e2158c1eb025e03cc159889f11f221ec46581ff1d9a0d5c365815106f21fdc3fc87850f6e0a2445e8841056223a2172c4ff10290ace2538c0d113e23e444582b3117904e61bf855102ea04e4549835f023208bc02d85e2856707fc12b8199056507ae09781ea858f227c15bc7cb102907ae44f88f910ca069676685f7010212b20a0c17f10f504be079835d0242050459180670666069404d81eb17ee166c0f9812e834b2c9c32a414181e60504259812101362fdc5ba81a51212044c43f866101f2011473381eb1b861da415b88f911d2232c445867f08420c0c69b41a582422dd4106851711f222f446582ff0669050609080f306ba155433281410a7a116c32a41418cca0484079832d06ba18d41c3865502aa0dfc2a88a8102ea1e941c78139045e38bc02d83170282069408f822702660ce41a082050cba1984163847508f210840ed84d505c9199678d865590f6157e0bf8864896b13542ac44b38242026c5fb8b75181a129c2af445b82aa0dfc2a88a8102ea1e941c78139045e38bc02d831702820694113813306820814329865d0a26116c25984b50b923a6a172c2e50005191e0cc888a8b4b1694336455f800e157a320c35f0136) (q (ReplayFast.packedGroup 6 0x18424e8cb511f2227c432835b079e020445e868104bd018647980170166065443d819711f21bb422381c10a4614a42b388ef113e22b4432853f083e0eb41e785f7010202ec03083e883831bb40d9419591e6005c05981970dda019c17c86351b1e111c06c838702b6329c27f8dfb032a23bc44f88ad0b4a0dec39a80bb038204d40a486a711961cf46e7812d0d3a0a246348c6b18ca095c2c68bd8836722b447c889f06aa17dc63681f704ae222a0cbc6ed00ce0be45718d5d08d622b444f88ef10f60dec05d81490d4e232c6e7812d0d3a0a2463488bd04ae31b444540db8a5a1bac2b340b38166005c47980db11ee237c07f865f017e2eec09f8c8b010a219445688f9084618841ac87dd04c6016c44540db83660d746d9886511be23dc43d8525055a23e42f8835901b61e8c15b871d04020be43a987f30fea1db43ce860900f205741088227117a065c64242b78a9622b405d8624855b152c21183cf0ade143437588ad0bde13ac31080bb0c5e106c74c8dd0836706cc47b425f883e20da0d9c8df04be23e444f852306ae1d4c3fa879d036601e40408bbf10c907f60fe84fe84bf15bc43d81fd913e18e445641f78a4623a444f88ad10ca19fc0ff8b70836718c430440db9b460ed2059c01711e602cc6d9886511de23dc46f854701b6197c64580ff016a23e4240862481b723bc1ae88df11ee36cc432852510f606cc47c85f1076a1fb43f987f50f421dbc382879d0c1201e42e68417099e036c31088bd042222b20d9c87b11de23dc2b7846b115a03541bd86210292232c353812d0d3a31fa06dc68101fa1b2446582f91bc502ce00b88f30166237c07f8c8b010a23dc44f8865115a23e421183590c4206ca059c01711e6237c05980db0a461b4c47b8865113e18c41da808118dd036e47b887b11de227c47c85490ade108c15b88ac81672efc27f807911be23dc477889f0a9217d421182b7115a15bc47c8ecd0a4631ba035c4530b51018674c8418802f235c03088f3002e237c0fe80b301b619e44208523069a205445e83050f221fe438583cb00d6284c44f40db83fa02cc06d8678837322543e588a681b7148c40a88e901b619fc4778f1b11960dbc1808c2904e20994035889e81b714bc291881511d219fc08887f30f5a36f40858bdb02ca20fc03c8369117a227c18285f704e2036a059c6790a9e055447c81fd0d9a14b43738d5d1e42379c25d83dd0ace0cbc1f684ab0df9005e46f88f300c2005c05981b9088e1d1422388ef083e0eb40fb86a711961a746598d6083ef23bc1d68c8b115a153c2238383081e05d41d881371a0a38bc12f85f9111506e64798061002e23a42fd8db305aa2192057c5230d9623bc43288e908a6151c0a787831985005e03088f3002e322c4568017015e0b2447c889f0bee3b343fa87551bbe020443240af991622b41648447078a02bc44f88e911f2179c28e839d0bee1fd420f879d1ba102be42080950286227c23788f8802f02bc00b88ad113e07dc47c8ecd0bee148c22387f50f3a06e447787450c5e107c6e841b98fda1e8429186cb10f60dcc0a8854b079e0ab44748841117a18f415088cb04d6222c1e7841f075a105c22d8418802f14bc44f8259002e23e40dc846f117a166c29e40178dce0b0c00b8de71e1e3b3c283854d11d201e408585ef0cf623bc28e8ddf1b7a1ebc3ab426790861fd20dcc52306e20a82030c8df11ae23cc03082f711ee06e4133806b83fa01ac45642678372108c310837104ce20540fe83cf01721b841b480790972232c180833706160c6c1a3823f0e4e22f43ad84e310821e6431783e68697061c42b42f791ee018447981b919160bdc4568db310ca0d2c13388cb0602390c19bc78d0fb617346cd42f7991622b46d983830fe221941a5840f0a9e05d409b80bf0026016c29e862104ce390c3c6888b0fb6108c54842d58a4a19fc2698111073a1fcc3fa87ad0f3a11c40ae8564855b151c78b41b98372235a115cc770da906e643d8181102a235c059cdb3015f21940be887a80c323cc03080af016606e446d88111426226a0dcc0af045622440dc88cc8457237c057889f069a1d4c3fa871b0aa21b4c30c822b115a033c21180b5102a01fc077422b869a1d4c3fa87550be215441b887cb08de377c115807900fa2c544b8820f082102ce4798061015e322c05988d31156117464588ab11b61b4c31b837111b6226c2fb85230fea1d546ef82d5173102ce4798061191602bc05988cd11221a2445140b391be23cc03080af113e0d343a987f50fb6322c22a88ac815f23dc46f80b311f2235c057859103fb39f440a40af913e15442fa80d503fa22b4057807d0c422f9a059c8df11ae02cc2fa889e816723e4645889f04e622b41b8862103fa0ab475480b50fe20e0c05942ad8eb21f5c22a41fd9bce01e41a488ad1db21d443ec845481670d2443288cb01020c043328ed880c319bc030867d016623344388181101502ce059889103731b4c19b40b38a460f543fa87db0aa21b4c318843480c319bc479806111b6233444988710be609cc0be837310b614bc32c88b306ca2104089897111b201e428f81110cfe1b7406d81fd03fe0c2418088a51106230406281f480c319bc47983d709a2226c43b865b115614bc46983730bee0d342918ecd0fe61fd43b6879d079e018420e83e900f2) (ReplayFast.packedGroup 6 0x6a62e281d91919047e08f81a9104d07660ec85c4859f146c28b885a8593383c75c42c3892e1a9c73f855509b620b46c542bf885e16b215bc6a9056e09420fbc60f03ee202a15dcec7004d0ade1268dd91bae16fc42f4071818e0e140aa820106c634ac04f899900e10ab621688f684c70e14234882513fe2afc249422f845e025c32a8263108221ec24b882d0aaa136c606827982921a9c465812d0ffd098e43d825f830a235a117c8ef047a08bc12a817f010e3b6c43242558306205211ec09710f508be1178097047a0614439423d919e08be1178086847707fc12b823c845f08bc04b822b046b05fc0c28916845f025c1178944846735ac07c422f831623fc115c2c110510866160808683fb0b044e04097812e22b20e7c25d0b0d05e62bc8afc812f025c45e416994062e820a3c403023329c466240d78f6e1e9c2738558812f035c04b814710ca235c42081191db623a447788df0b3210840bc831d11f1051e04b80d70aaa073c46b837f10ca2054420848f0a76331c573859f11d2136c477810b0dd2150c0a380d50a2a114c77688f70c4205a43e087c304d20c4c3d587db1a7a29ac23641cf91ae0d6c432881511f221042cf81cf11de07560db8086839f21044748519039e237c21c831c839f2104474867f014e14e444f883f128e042c65141b78a72331c2438166812f146c06b809711ae05e658b837f1b3e05a644588f704c6173c310842d0c9a1f7c3db8168812f062406b809711ad05a62a184270969025e1bf8d9f0aaa23e44458179181a232c0e781b7012e021c47786a7099a1a7426f8cec812f150c04b88e9084e05a204bc44506fe367c4458c0d119606dc04b889f04ae109c66f417991f2155447b86ef04c62c9c0ea889e812f30341bf8d9f088a027c30580970b5e28c40fe81788313062440a40d7917a22b406b818c842f26d434e89a281af0864115821901ae086410b822b9b26180a10bc2190aaa085c043818b113e2194477825908ea210426686a71196136c53042238842156210cc2170316219442088df11f2168447442178582180a0fec00f00c503ce079864a81af062c0fe808711be227c43288f711de0d2442085f51bce23a403c84c701ad07f60c58f1110c905e61178a6702f1025e1b1860b19e2025c19982030dad06360c6881483ef10fc21c88da83cf008c75141d58c420afa0e4c28906ea2d6420641c1888a027407c41bd81fa1ddc36241b986be21d20d9c2cf1879065e66e8685021a09520b9c3e102e506562038e2707420faa0a7c2190f11025e04b8928824f0d9c36f41238d5e327a07bc2b9010902ce2e783070165036e6e982dd05d903360548f0e816733f45e08c8e815708246ee4085880e10241d183d3002502062e684290c9d00b61b6853b1dc600b203ec4a10f6228d2030c76b0f12022a00bc6f71d9e2204283400791e6005c03088df00fa020400380850b821bb427580ab102a227c1aa88f90f960d6c65a88ac8157197c2a686cd15c614b41f2408191be001c03e8085102a0204432856b11ed020604088f880fb237c066800700fa1bb4275854d0a5e12745a98567098a130420e80d3194e042c5df80790a5e054c27f88e90b8e18bc0a8854b079e159428e8a3714720bcc3cd84510f5a144c1d480210cfe143447c40818a9a112c06d407d819a237c5df8079000e01f427588410dd623dc40a88bd11f217c4597852313b901f629780070a9a23dc4748815079e01f4225856680fb14745df80790dd623e42f8867f0456130a003c8df000e0204477807d0cbe170405a8815113e0f3c11a8e9910b901f603e80cc8103020407f88f8810301f409180b280fb001c03e849d010a034c42088ef09fe171c4568815117a05441bc808111f21b2c3e58353113e0f243b3837b05f20524465812d051208cc51a40818dda2efc6ae8cb915ae0a042b4407d91be001c05580f70da61bb406685c1102a020403e88ef0da618cc0a781b90a461b2c22983cf084a151c22785f7113d03de4778085093a13fc2e388ad11d220540a88549079e1f2c22980f7113e1cac1e48a3506f6232a055c0ab11f2048e07f80cc815723bc653810b177e01e447488f9102a147428681e70bde19ec42c8d2f1b79001e46f88f70156001c4778123102a23e42b58864824713fc420881511f222f42f8852308761e443f687f50ede1f6c07e82791196129c44540af909e04b442b40ab800e02ac05788f88167204c43c817b10c502ae653810b000e23bc47b88f911d2148c2f8867f14f236f2003c8df01fe001c06681e70d0e1bac09180ff0a1a2efc47780ab1b2a16142ea846b00ce0354069837b0d4e0c5c0e480b2800f03fc00380cd9d062052003c8ef194e2efc07f86eb03ce14340558d950c02088c03381bd05761a9c0668697000e18ac0ea80b3902a23dc46588ad0d3a09a411d40ab8dd60d8465a81fd11ed018600b88f30166018422386ed09d60e9446f854d05861bb42758067088e02ac6ca88e911f218bc33f841f1aaa085c5c18ec1024d02ae22386ed0a9a159c29782c309d606cc040c4e506a9018647980b3088e005c03082d90a521bb431a84dd1b1d018647980170166020403088de81031bb403382f907923654477887b115a0dec05d88cb025a1a746e78a3505121cb445e877318da02ac445406191e6005c05981970dda)))) (q (q (ReplayFast.packedGroup 6 0x13602281c0808f3c4447c4011859a00440068017825223e2008c60500221554379800d0efa027424b88f9002e046c08a825f10f60254533804e802f0a642aa8695105a136c3408d88802300347888604801b021c4778555002e01343778047001a157c496822f117a00342aa80170dde011c49688df06be022459a8011053a1514266816d05da3442026c08711de011c02680610136044c45e800d002e011c02680610136044c1af8e63010e02bc18b832d010502be023804d00c2026c089835f166a06e4006801711be15140a880870aaa1334057869509b623a42298683051a335444e8199111102be2668047009a018404d811306be2cd40dc800d196a0df40a9816b010e15541638535173a03140e58cc70aa60cec12686570bd60d0423b81bb1115018603088de8113003400b822f010e020c5ba88ad0112059446540899192072444e40839cfe1a9c2aa8695105a136c0de86811b0d018611788bd002e0bd2026c55f0019005e04388ef008e0134006855f1b26044c00b84a711be22f447b88cb0a2e10dc07e4017801a01342af8d930a8a237c47b889f1116145c00b404d810e23bc006816b010e011c16d837b02922b8c117817f0dd239fc35382c31902102c057404784be003200bc4cd05ed00360068017008e21ec043804d00c22c1405e844909ee07a413e8cc702263a4a030c04d06fe08bc23c835f0d9a3c3c6c98b550b6604042f48396809b069458b823d05e6237c2a18224808f21ec00b80870aaa05541bf8047009a025c06380bd01060222026c0870aaa01340a24047802e06941bf82db061a0bea00bc87b001a021c00b8b05018e02f427b860505621c5c13e81131d263c3c13c4017801a1814117823d002e021c2aa882d09b61bcc34a8d890d0223e200bc22f0aaa364c00b808704360c4a006c0cd00c2003443d8047010e155404480db017a031c0aa837d0107021c04180f3822622f206dc0870aaa01360268089817a031c1be86ef0cee365465a8cbb0669013614c8b0509ee02f4063815506fa021c2aa8361010619dc47b8335166a3b9406d888b05fa227a006c061019a021c2aa800d10e621dc4e0886f0a822dd44348273009a077443c404d96ea21a404388730a8221c428b8de71e1e02241d58e0305ba03cc17b861f038a219a006c00d0c0a2dd430c85550dea23e444f88f70be6348c13988d6801b2c1428184f7017a031c1c28155010e15540418605001a3c3c701804d0dee2bba030c87b047a0334030819f008f011c16342239cfe23ba0cfc061028b0514185814506fe021c2aa83610cee0be445688f711de18842a188df099a088c3db87bf0fbe1dd43d08a91033e222c05a8b35198a232c73f812b051212ca030c60516ea01840a288df11ee22b415988f880c32dd446b8095010e379c787807902160b3c454889700c2230a167c095045e021c2aa86f7062a050c73f8ad2819b0b3c066887b034b2b8c04381d308ca044c18188bb10aa22cc0d2888e86072b8c46f82f58a860a74112c4210449033643d82cf010e02f43028b75012a033413cc8f911be021c44f827911dd052e42a818b1161020e100808302950b3e18682ce808f030c0238cc4859f0c0c11e822f010e0b3c17a887110e6240c28b840b1a2221e217acb170a860a7411242cf860621ec167823d162e0bd2181c3030c0a21ec0438095062708bc0a186a7062a155426f84d519f6350473f88a9119e096444b430386060c3621088de86170b3c17a430396ea181429982fb859e08f417ac543044b021c4778d1111f103f62a284cd044a03f212ac51f04a909e62a08278810b14c404240f78a6203da0cbc351032d01ae28f806a857b147c6fe40119b660c0a006c00d00210a9634082a483570af40d542238a2e088a0fbc1f7000d08ee1ba823a83ab0d7c0ea42bf857e001a0a2c145000d047e347811e85e7166400341b786be06da148c15705210a7614e8006845f0a6411742e385c616c2080c1570201004600882f485af17441838c58843314542a0821881e717d421b80f2837b278c0de89d485570c1c0cc85cf19562f046a1428d8d06145c3658f0b07b20aaa0dec68305fe06f213cc43309961f1212ac68519ba391c23841c982a204b40e442358bee12b4766422b8a861052111c543044507261ba82890a820bfc266869d03920b5c27787b2844b34843ba42198ab23b5c60341e18f323072030c1ff04b20d1c17d8061011607843c4867b0ea2291c1424165899a0bfc146411380ba165c089887b053208bc10c8087160a02f427b822506ca12440548164844b0174302421980ba0b04302405d853208bc02e82191a4e303405e827d14b20cc202ec219053208bc52c835b00ba16520eec2dd03ba21c210cc11310f505b647a889d11120bdc46e41138432044c0b6816b045606144ec89a713ae135423d4219846a05b6089855f1082060c0b582990aaa08bc0b688151db6021c41684db04f223ba0b6c37d061a0bcc1c9411384be0d9c0b582990aaa08bc5718a5906fa157c29d8ae7108209547318c0d1e220864089881b02921a9c112882d09b60314615830b1cfe31e40b68c2c861723b42e7888485ef17d421b83230ab10bce56186f2809b013455e42ed886e23da16ec087099a21ca046c5550afd01de10380c107a6023403b42d5855e018a0eccd990c51) (q (ReplayFast.packedGroup 6 0x25d4137808082a7303404140418082054c1c08e6306520bbc0e1824b000e01fc221828282a70e046e04041848601020a7c14f02a635dc1dc8d5a82a70f041de8d56829f35846a783c71ad1022e1b881ff029e022a0a5c2e91201051e12e8d28824309bc090414189f2321a09ece17036104e676282468267126424d8c7a820b13ec2ab40cd8a5600bc51885031c3502b62958aeb1cb50146160800680631734082865f017e0504018813d06fe04146cf80ff0056014448789a3133e26ec10b82ff0d021b0c6e34051815a00ac07f813d0cbe02d402889e5123204e44e94051991618d406a80ad0c42097432f8d1b03360eb46844031827a0dfc082865f01862eec0568c8b0a9e055431a835d01aa0e3c0a382df019a14a40288001068609841028443013e1dc40fc813307de00c2066c105028e13740668006828f197c05f814180b62e2a09ec105075e197a08cc05b0711041605685cd0c42322c32f8635020a0dfc0288119017e0e2406a85df1ace03d40148d730772356208cc1050cbe030c5dd827d00c502265468088820b04146458bbb0c6a03542ef80ad000e03342578ef10061041607a865e806318842148030806b0dfc1ae838f02aa00d40d140ad991622b2054c67f0a3e0f6a050c54d0dda14ac1f9408f9b4a2402037c571156d015e70581d8802b00540ac81551b41014e3768cb4805700ac0db80068057015c1bf805302c200ac4b7898909ee331c03780a9028e37b202bc05302c2015a037c0a7000d014e015837f06be01bc10080ad0142023c08284130b1227fc02940a9805605841bf835f04fa18b466284f502e901be015816106fe0d7c056806f015233140658c10815b059c0a584f7150101be0158161198e100429c80ac80af0dfc0ba84f7023237b2015c057198a0dfc0ba84f71bda10040158161094e28a202bc37f06be054c09e8057152613dc2828ded198e00ac559806f06860b7c1c74057826e04f4285805717ee16247614057827a24941af805702ce13f40b181411415058e0128e9282c33b6c003414b82c2059c71182d0820b0dfc1af815302962a4c0ba810512220d0c27e8cc682970dfc1af84f70a0a16cc663414581aa30820a0c0730e6104ee2da85bb0c7e19146c64131869a3792083c09f0c16111420340f78d9a0d9c39883830a9e0554296828b0af615dc2f485ed0d46188c5638513020e118417885ab001e0c3c0e8400d888603da003c00d000d04be006829a8237003448d4115801a238a089c00d13cd04065c187c88183030409d876081fb03241c440f38d9e1b442be40db864e301206bc60b1655033629583f6818f003448e4019803224ca062c0c50bb619446a186b91b21031633d86b10ca2360c35f8d44817b3b1c0fd40af93c225f415589b2813700344f44095801a2602046c00d1291021e00689b680d71324723806a810700344e4407f801a23ca038c0b5039d01860a883530d960a241928a34809f133c51d4017801a2132008c6e70c0d00360088061001a005c0c2818b10ca21ec477804f05821df40b98f1b11f222f408588e91196169c15e401180c2005c0c2801110f501860c6801780c2005c03f814100e1005e038815b01060b3400b4061831201c200bc07103120034030801711ad0186038818900c2050403fcd27002223ba030c0710312050446b807f00e20624008815b01060d4445688f711de0ab444f86210a863c6c3d281ff04ba232c05a806080ff0044117800d0aaa027c1ae8b270bca08b410188ef06ba178c5958b8a80e3219403880bd11ae01fc0538113117a025406281d511de150c04d407f811a025404380af00fe04c445e40af812a02bc089835f06fa054c1008211034e26642514087812a021c2a188ef0a320afc688405380a6300203fc113111e2014459807f04690236369808c815f02bc43640bd91ae01c4062809503aa150c47780bd0137146404d8814818b025417240bd845e08f4057c1831009026e2178d1080e302f40388865030623e446b83fd10f501c647c8865017a060c46b807111de075443d4071817a3c3c085836d1e42060c24b809b015e029c46588f710f6044c44f843f117a0d3c3538e7f099a0a2410c88e91cf601c4054841280e323dc45680d50c420dd45e38070815f02f404d80d90aaa07dc46f844d0a2e150424b8de700f23c3c2aa86a71cfe13346b7855909b612143e081e10509026e2a088d71e1e042c7908de70306026c053809111ee21ec2668113113e2acc21f88bd04ea331410c80b511d202bc456862101ae1f7c21e409b91ae15046f38079030603640fb88f710f6133446f85170ab21efc3e087a10f32160c3de88ad0bea026c44f40bd902a02f44ec8095124502f60278864815f0d7c25e409b85221b340a98f2109d2104a04bce190ccd025676d800c81130c5c033406185120dd439384f100c101c605c81ff04b6018627984ec80bb3acc5fc816280a30ec4652805102e1011e30887148023004404b88bd001a01c40894011808e004447b85190a8210b46884047801a011c432851b099a004447b822b0f861e5c15685cd075a0f32027cf11001900460068011009e3b6c0308083025e017404f8210810708bc11e817f10a90186008804f012e074c079404f801a155402781fd10da0614458404f801a111404b80c7038203e40a5809f0225) (ReplayFast.packedGroup 6 0x6472a83fe803b266c12282410e8a1a9c10483391916172400e839b00b60c5c147811f0af900763a281490d4e372c24180198112053a009c081028214a43a280151916052401786a706fa0034195838f05f2081c10483390dda11ac2e5801914b201640f681f9058e004c01e8dcb021602240a7848908be001c1d0885f0b920914406886d0082213a00cc5cb02920c5c0d5884103260e6c00980b1056e01242ef85a30c2a1a9c406880f003a00946738d691aca31c41698018804b04cc1df81db125500766b181bb075a25fa006c081000e005401787450d4e0094376837d08d6322c00e8a59051e05240c9800d055e0ae2006c529055e014c006840517ea01bc0df401d804a00bc376837d08d6007400f82af00a60ae40068b0d17e9007e03b8059107100763a280151916052401786a7004a118c376837d08d608c406c815701f6372c22c8329067a0a541c7831703ae07bc164803300ae15740338c7307e213640fc8089003e00dc0418c49003a35fa041c095003a020c5e986430b1502566c883c11ad900de01b8cc107823362044c7450445019e0bc80f10329015e33a848d0d2500ce586867518e6157406e40258a5200bc376837d08d60054003807708861d1401282af0026055c08b810300ae01bc58680670916157400083b708ee0f4401987450d4e088c0a74067961a01bc3a286a709063a5c1d0824f13ea175c0f680c480af01dc1be82af004a004c08b84430e8a005401786a70a521bb4235800100c616cc1c6804f01e2093412981c703e2375c6ec80570d26120c062404f8886101c24181b0805f0df41ca83291916005402780891b76019c003852b088600bc75e81050a02052420281090571023670783b28107310461f83c11885019e1be8395002a02246dd804f0652322c041806700ee14ac221802f00263af4280847c80cf020c00a837d0112013c1ca832b0652019c64583a709d605246e5839b03dd020e00a837d00b60222029c02905a9013e00a837d011237ec54681250a520e541958067009e159c07a81ee809f00541be8089072a0cac03381ef009e02042b4404f86fa37ec54681250a06156c241837d1bf62a340928529000e03c4202404192860a24462894c802b01fc00a8767011a0df403f80150ece1c74057808308d601046068bff009e0254029868111e902560bc8ee080a7260c1838cab033226e2027cd8517fe1d9c3a28695009e260c1838cab19fe07943f48d42809f1a0434189de802b01fc020837d05ce013c1ae83c91bb630043b08dd7002a0b8a027c2f900fe02bc0b0808306fa11ac020869b009e243c4dd8681054e13146c786ed1135013e03f8311015e361417c81610106010434d834f012a1a04003852b009e1bb40298569098a0a9c483404f80820b84173831100fe02bc6c2816101060df40558015018e093c19583951242149c04d8745009e23b204ac0af0129014e029807e812b0c4403f837d08d636144c2800711ea14ac029c6ed00a60252057c07f06fa11ac47c800701061a0431a816100fe0df42358041181a110c04680b30e3a02bc3b080f2815f110c340854d0e8a396c34a812510ca177c26280af021a095462583c7188d02ce31a808d00fe110c29580830d0205841be846b0082303417382e1015600540638c1b049e0cac1ca80b301821d1404d8864816718d405940f3818202ce2db817900de02ca060c6350181031e1be85bd0ec2375c6ec8ebd01e60e344fc40ab849a02ac12840c19dc21a8c2ba856d0bb202ce09d85bb1a3a18ec692408d80820df40e1831116222cd4780832b03ea3bbc0608dd7181e0a4a029c04105ce0c4403f8c0d06fa111c1e486ed00a62ffc3a285bd1e0606a2041cc0d1179010603f804106fa11ac47c404180820c44606808d0166020a029c37d088e014c3768669065619ac2c7824f039a1772059c8bd000e110c3a2852706b223bc027c2f91116013c262868105ae1b62027c681000e110c2b486ed0db223dc3f98705009d021e296807e8107021c606808d000e020c221852b012b3b242b440838da61a540ad8125025e020c6278114810f303436980410d2a02340ad812506220be41c0838d016604bc29b87f30eda02540418115032e0434110819914f629f41438e31010d02ce020808d0102026e376838d181a1b4c34a815b024a149c17c83810136272c34087910fe61fdc3b6870911ca065c110810d0a420a1c6228a7d14f60d0c10982011135026e18882f911d219fc66187f30e0a001c295888b0b9e1b2426284c90bfe158a046c16110c902062218006808330341c0883500820dac0338e630e3a0d84040890f011a031c3768921122a0aa4483408d8236244c37680b3123d0206731836100ce0484040809b0dda27aa040c12101020104731832b195202d41c0832905e204ac3d4834500ce1c741b58153011a1a046e387ed0fe61ca43b68163063e05620b1c54b02dd056604a8641010d054e37689831372252c0cc83070a961a046e387ed0fe61ca43b68ecb02dd0486606804106d61c74731834506c20e0419482f106561ea46548081025602d405981530a96227c2f987b90fda1fd4394875502de0c84090888a82a724bc1548936816726ec4c2819904de02ca040ce6306c230344e68c0d0e3a267c606806702a61bb44e5804106d617cc3dc87f50fb6))) (q (q (ReplayFast.packedGroup 6 0x1fc28688f9000a227c0038027102a110c00b800d11ee23a42f984290cfe17346bd81011ae1009e03f850d003a009c43d401d91f2001444f807f00222194003829f002a23dc40a84310be609d42e6808e800b01fc0038035009637ac04980a5000a21ec5dd813f00390016002804b806a001c03f852b007e012c221809f056a08ca025c03f10f601fc008804910c900d6003807f01be23e42f7860b11ee00d430d807f0022219421485cd029500d601a800510f500d6100835d000e00742ce80a5006a089a002c07f00222194002804982f62052022c07f004f00440bd8864803b00fc022802700fe00fc1bf854f15022eec0aa871d05be000400e402780fe03fc47c801110ca24043fa871b000e0a7c47b8027102a197c21880b5113e01ec13a80ee808b01fc07f88f9000e0a7c47b837f0a9e2a045dd81550bde17cc44f871d192a0b7c00e403f80fe001c14f88f7004e2054008886501fe23e41ac852706fe153c540865f115a09a430d8a0f01a210c41248da700e6227c2f7835d045900e600380a708cd00ae0cc80028037036403240038036325c0158c93078632641df800300ae006c64b802b19260efc00183c31932328401c849f191d00e600d8c970056324c1e18c99077632442c985e10d72327a015c0690036325c2dc85c319321ad464f401b805632640228c8f0036320c01c805f1921006e0158c9900ce006c62984af0962324c64f83bd19223b143578c9c8037012402d801b19223b1464e804900ce0674556803f193e12a4030403f80561abc64c401b80ce00ac64c8049077a324c0a6804b193e0a045eb805b08c6135c650801b0b0217342e88113007e19843a38c9b1be60f8c1cf405b80b61382033c04900b6137a030c27f000d01260158c9900060f1c1e08c9119263b140a681231939011603f82f9005601140018049000d017e1de8ec71925012664c844300ca07ec0248ec700be324c01483bd192101160158c99078e0f046488c930052012c05e80628057063c649807f00c2000c1dc8c91026a00ac7628191005230dc26b8c9d01c601145d080f100c61df45eb81f902ba323c16282a310a9018603f805b8ac2328202bc6631941014e10587e50811011e13386da808301ac6654037827a00da01ecbe317aa126c5f0403b81ee01fa01bc443015900ce1bb8060806303f4067402b8b263912013c03100fd00962b7807e8047021c311401d84020d741be834280232efc003809d102a10ac01282cb005621ec00380a7113e2efc04e88150a5e007437580111e1a3af447b88ef029209d40968c66803b001c053889f177e027440a802b10f623e401188f704ea17cc01383fb07f202dc00e88ad01a603543108c2e803b00ac1af8bbf196a158460b87950039009e00380a7113e23e4013888b004623dc2f98bbf013a205413a8357005600cc52c8d0f117a1a045868d128067001c04e881504ea21ec03c88ad043a1d3c3ac84948047001c053889f177e027440a802b093a110406985c7004622b2013c007014e227c5df809d102a009403c8ca702160d7c0eb826d004e22f443a821f033217cc001802d888223da013cca7023a23a428f8bbf000e027440a80a7113e09b4015887b004a14bc33f802711ee12741fa85c700fa23ba013c5f30a1d009600380a7177e02741af8ca7004a2054465889f0862009c47c85f3049222b458d888b1cea0aa43ec88bd1b46047454c88e8804f232c1bd8025177e001c04e88150862029c44f835f0dd62b9c0168f0d072222f43238002804b23dc4658007014e129c1af86ed114221d40158bbf013a127406984410a5e0fd444f888b117a0664071402384b63052010c07f0102001c03f88230272011a00ecd031a0e0eec68b401985d6025a00bc6ed005d003e00a801d0196003c00b852b08820b6418c8315004600641d886a709ba0a3c01085fd18220652010c6270ba63c9200cc00f0032005475b4019870a007406580170882003c29582d9062a098c0aa83190342005400c81e700be00a420384050ca6041200cc385002e110401184570a5605542a780150cce00040ba84a509560374010801919b600940748814804b2f941e38bde8033205407680e70031008e1ef8017801e0074065801500460c5400b861d0731008e0158e8d002d003e007801d0192032c00a807f0a56110416c8143047215cc011834b117d008e18088d6801f009c00a801700460074065806500be304401484070066009401b865d001d00de67580eb17d60f045f440339c320aea013c01d019600540198e191d8e009c03240338a56008c2a7801d002a0e140ba85671c7600ec0148407004a197467580ed1029009667b8cf9077233d2011c44100fd00761c287f100fd00665f78bf3077a2fb200acc8b00fd004e2398508801f34cc69683b91a7100161ae82010e3a004c72b800106fa11ac01786ed06ba004c38e809f003a00542ba85ef000a08041a18297001e006200ec71d002608041ae81f30451005630980f11485004e0008012801b0004006801500b2006613b871d04020d74087877103c50056000800d00271c74100801506fa0c5c50b8211055e38ba006c01306fa0034195838f002a07aa009c0810e8a32cc01786ed06fa0034195838f0026266c2ae80810e8a0054353820706820cfc00e80f90162008c0da82511bae) (ReplayFast.packedGroup 5 0x1bc446b800b113e0d2400a88ad04b2390c3c38759001a1e2c382878d0fb623dc221852b1ce2131436486c70cf6088c3a288e90d0622f401185ef0c361922006c00111ee002c44f800511ae000c43d8015115a0dc403f854f070601c46d54001801a01fc001887b000e038437388f9002a22b400288d70016227c12c834906e2110c2958e710a9e055403c809d013201b443288cb0a4e0c040238e43185230c42f787890cf623a4391801302be000408583f0801b01fc001887b000e110c07c80bf001a01fc001887b000a235c184830111160464465400d800621ec03f800701c21b9c47c844301f202fc00688bd00a2219429380c3016a0054456800b113e07fc00288d704b20d241b88e43026230c43c385ef11d21d64203804f074608fc0d980630c3e07e4333400d80fe000c43d800701c21b9c47c8015115a001446b800b113e09641b8830505421eec29388e9003a2192005c00310f601fc00384430a5639c4070800511ae008404f80f9018602fc33888f7020e08543058ec500521dc406d80190dae018c1c481af11de088c35385a7075a34c2001c00511ae01fc001889f001636cc006400b82d600140018039113d000e00288d7002e000c005801f10c9002e00288d7111609ac106800700fe14ac028805d005622f2001c01111f2001446b8373000623dc0be8865030220540288009846e22f2001c00511ae0034005807f000e11043a288ef000a235c01288ad04b2002c03f80070882004447c820d06e605442958181102a0274028801d196203e445e800900ea0ad423f8cb31bee2a742f784830006022c107803c804b001400588d7000e007c432801700ee007200fc00502fa235a00ec77d009a380a005c00511ae005c00888f911d2147c00288d706e6002c4568259054222f40be805110c9002e003807f00ee23a422088f9000a235c0be801f00b22194005861d013a03943be81c1117a0c9c195891102060c14269808d019a00dc054855d10961372008c00511ae004400bc1811029004600288d7000e3c44006c17d10c9001603f8007000a227c00688ad002223e409486eb11ee035430d8146802300344568005113e01fc003801111ee1bb422080171196228445e8617111606b412b802a802f01fc00888f70dda0034456803f10f602ec002889f03fe001c05088ef146a00cc39788bd0eba31b411d888a80230034456803f10f602ec1bc8005113e01fc00881df10c90036002807f000e009c00b88f7003a21ec0228815088600bc006802511d2208447c806f0cfe10a42e68ee91ae9007603f80ff0039005e03f801110ca001c295844105b2005c024887a804f)) (q (ReplayFast.packedGroup 4 0x3c6c5408865026e23bc25f80a3117a32c408582a5008217bc2f988e9005a0212006c0050002205446b800d000d003e0048001102a01fc001887b000a235c003827b04e2006c13288f7113e22b406b80308017001446b8001102a000c43d8009070601fc0218e7c8013001c00488f7000621ec00780108013000c43d800b00220e1400288d711960dbc000881500fe153c003818702ea219425b80a70c1a23e4004889e8023002c00081688017004c0058001102a01fc001887b0a9e001446b80070a56033c2b388ad0882099405c88f701aa186c60c400b8002205400288d7000e002c44f800d814e39f2005c07f00161b9c47c800511ae000440a8271069201fc001887b0a9e001c29580cf0dfa36ac0bb88ad0706390c3c481871b46219408880550c5a0244474813f108202e411186a7062a307a005c00511ae000440a8271000621ec03f88f7019e22b430d81448003003400088f7000621ec00a88ad0016227c0ff800511ae09641a4807f000e0384221852b05f2004c008875b0eba1d443c686f10a220c1436688cb117a3c6c01d83670516049c0298730802701fc001887b0a9e001446b8dab07060c04465400d800223dc2e6800c8023000447b800b113e001446b800310f60054456837100e10036002800310f601fc00380e10002) (ReplayFast.packedGroup 1 0x6889f001e001446b800b11f20d34001887b00120e0c000881500fe153c003818702ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24555 : (runProg 6 (evenMask 217) (s24555,get4 s24555 0) p24555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h63 h64 h68 h76 h80 h88 h100 h103 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4117 u12 12) u63 63) u76 76) u127 127)
  have u81 := (R (R (R (R Z4118 u12 12) u63 63) u76 76) u127 127)
  have u33 := (R (R (R (R Z4119 u12 12) u63 63) u76 76) u127 127)
  have u97 := (R (R (R (R Z4120 u12 12) u63 63) u76 76) u127 127)
  have u36 := (R (R (R (R (R Z5020 u12 12) u63 63) u76 76) u100 100) u127 127)
  have u39 := (R (R (R (R (R Z5035 u12 12) u63 63) u76 76) u103 103) u127 127)
  have good : Claims4 f s24555 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4736 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z6064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z7084,Z1969,Z1969⟩,Z2769⟩,⟨⟨Z267,(R (R Z4940 u12 12) u76 76),Z267,Z267⟩,⟨Z1225,Z6238,Z1225,Z1225⟩,⟨Z2176,(R Z7397 u64 64),Z2176,Z2176⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z440 65),Z5073,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),(R Z6454 u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),(R Z7644 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3323⟩,⟨⟨(R u16 Z785 16),(R (R Z5411 u63 63) u127 127),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1590 93),(R Z6600 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z7820,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4768,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R Z6100 u64 64),Z1128,Z1128⟩,⟨(R u39 Z2032 39),Z7137,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u39 Z2797 39)⟩,⟨⟨Z290,(R (R Z4967 u12 12) u76 76),Z290,Z290⟩,⟨Z1322,Z6278,Z1322,Z1322⟩,⟨Z2212,(R (R Z7511 u64 64) u88 88),Z2212,Z2212⟩,Z3045⟩,⟨⟨(R Z506 u76 76),(R (R Z5189 u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1474 29),(R Z6488 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),(R Z7680 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3427⟩,⟨⟨Z920,Z5443,Z920,Z920⟩,⟨Z1755,Z6634,Z1755,Z1755⟩,(R u113 Z2558 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,Z6140,Z1186,Z1186⟩,⟨Z2070,(R Z7230 u88 88),Z2070,Z2070⟩,Z2853⟩,⟨⟨Z329,(R (R Z4993 u12 12) u76 76),Z329,Z329⟩,⟨Z1355,Z6376,Z1355,Z1355⟩,⟨Z2240,Z7537,Z2240,Z2240⟩,(R u60 Z3072 60)⟩,⟨⟨Z557,Z5256,Z557,Z557⟩,⟨(R u93 Z1497 93),Z6524,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z7716,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩,⟨⟨(R Z962 u17 17),Z5594,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u36 Z1824 36),Z6684,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u113 Z2614 113),Z3759⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z4917 u12 12) u76 76),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1207,(R Z6186 u88 88),Z1207,Z1207⟩,⟨(R Z2133 u97 97),Z7315,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2880⟩,⟨⟨(R u16 Z361 16),(R (R Z5036 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1390,Z6416,Z1390,Z1390⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z7571 u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3207⟩,⟨⟨(R Z718 u80 80),(R (R Z5326 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1530 93),Z6558,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2478,Z7774,Z2478,Z2478⟩,Z3545⟩,⟨⟨Z998,(R (R Z5849 u63 63) u127 127),Z998,Z998⟩,⟨Z1940,(R Z6973 u88 88),Z1940,Z1940⟩,(R (R Z2680 u100 100) u124 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4740 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z6072,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z7088,Z1974,Z1974⟩,Z2775⟩,⟨⟨Z275,(R (R Z4950 u12 12) u76 76),Z275,Z275⟩,⟨(R u29 Z1255 29),Z6252,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z7494,Z2182,Z2182⟩,Z2982⟩,⟨⟨Z455,Z5088,Z455,Z455⟩,⟨(R u60 Z1431 60),(R Z6462 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2322 109),(R Z7656 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩,⟨⟨(R u16 Z792 16),Z5422,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u16 Z1623 16),Z6608,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),(R Z7831 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4785,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1143 u88 88),Z6118,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 (R u36 Z2036 36) 39),Z7146,(R u39 (R u36 Z2036 36) 39),(R u39 (R u36 Z2036 36) 39)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z294,(R (R Z4973 u12 12) u76 76),Z294,Z294⟩,⟨Z1329,Z6350,Z1329,Z1329⟩,⟨Z2221,Z7516,Z2221,Z2221⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z511 u76 76),Z5197,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),Z6496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨Z929,Z5474,Z929,Z929⟩,⟨(R (R Z1761 u97 97) u100 100),Z6648,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R u49 Z2578 49),Z3688⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,Z6148,Z1192,Z1192⟩,⟨(R (R Z2077 u100 100) u103 103),Z7270,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R Z2862 u64 64)⟩,⟨⟨Z340,(R (R Z5000 u12 12) u76 76),Z340,Z340⟩,⟨Z1359,Z6384,Z1359,Z1359⟩,⟨(R u60 Z2245 60),Z7541,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z561 u76 76),(R (R Z5306 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),Z6534,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z7730,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3501⟩,⟨⟨Z972,(R (R Z5646 u63 63) u127 127),Z972,Z972⟩,⟨(R u36 Z1832 36),Z6696,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2626,Z3765⟩⟩,⟨⟨⟨Z194,(R (R Z4922 u12 12) u76 76),Z194,Z194⟩,⟨Z1211,Z6196,Z1211,Z1211⟩,⟨Z2156,(R Z7341 u88 88),Z2156,Z2156⟩,(R Z2890 u88 88)⟩,⟨⟨(R u16 Z368 16),(R (R (R (R Z5041 u12 12) u63 63) u76 76) u127 127),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1396,Z6424,Z1396,Z1396⟩,⟨(R u45 Z2301 45),Z7606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3305⟩,⟨⟨Z722,Z5334,Z722,Z722⟩,⟨(R u93 Z1534 93),Z6570,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2486 u80 80),Z7785,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3550⟩,⟨⟨Z1017,(R (R Z5868 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1948,Z6983,Z1948,Z1948⟩,(R u113 Z2714 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4747 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z6080,Z1101,Z1101⟩,⟨(R u39 Z1984 39),Z7093,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2780⟩,⟨⟨Z282,(R (R Z4955 u12 12) u76 76),Z282,Z282⟩,⟨(R u93 Z1292 93),Z6260,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R Z7502 u88 88),Z2186,Z2186⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z483 u12 12),(R (R Z5114 u63 63) u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1444,(R Z6470 u88 88),Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R Z7663 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z5429,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨(R Z1654 u88 88),Z6616,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),Z7840,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6126,Z1148,Z1148⟩,⟨(R u39 Z2040 39),Z7165,(R u39 Z2040 39),(R u39 Z2040 39)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z298,(R (R Z4980 u12 12) u76 76),Z298,Z298⟩,⟨Z1336,Z6360,Z1336,Z1336⟩,⟨Z2225,Z7524,Z2225,Z2225⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z534 u12 12),Z5208,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),Z6504,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z7703,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩,⟨⟨(R Z933 u81 81),Z5492,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6658,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u49 Z2590 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4906 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),Z6156,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2083,Z7307,Z2083,Z2083⟩,Z2867⟩,⟨⟨(R Z349 u103 103),(R (R Z5007 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1370,(R Z6400 u64 64),Z1370,Z1370⟩,⟨(R u60 Z2254 60),(R Z7545 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z6542,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z7741,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3528⟩,⟨⟨(R Z985 u81 81),Z5678,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u109 Z1905 109),(R Z6712 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 (R u36 Z2648 36) 60),Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4928 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1215,Z6206,Z1215,Z1215⟩,⟨Z2162,Z7364,Z2162,Z2162⟩,(R u113 Z2921 113)⟩,⟨⟨(R u68 Z380 68),(R (R Z5047 u12 12) u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1409,Z6432,Z1409,Z1409⟩,⟨(R u45 Z2309 45),Z7625,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R Z771 u80 80),Z5347,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z6578,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z7803,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩,⟨⟨(R u68 Z1025 68),Z6036,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1957,Z7009,Z1957,Z1957⟩,Z2748,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4753,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z6088,Z1114,Z1114⟩,⟨(R u39 Z1999 39),(R Z7114 u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2784⟩,⟨⟨Z286,(R (R Z4961 u12 12) u76 76),Z286,Z286⟩,⟨Z1307,Z6270,Z1307,Z1307⟩,⟨Z2197,(R Z7506 u88 88),Z2197,Z2197⟩,(R Z2998 u124 124)⟩,⟨⟨Z502,(R (R Z5182 u63 63) u127 127),Z502,Z502⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6476 u88 88),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R Z7671 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3388⟩,⟨⟨Z894,Z5436,Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6626 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2554 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4804,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,Z6132,Z1158,Z1158⟩,⟨Z2045,Z7206,Z2045,Z2045⟩,Z2844⟩,⟨⟨(R u39 Z310 39),(R (R Z4987 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1348,Z6368,Z1348,Z1348⟩,⟨Z2236,Z7533,Z2236,Z2236⟩,(R u60 Z3062 60)⟩,⟨⟨Z551,Z5231,Z551,Z551⟩,⟨(R u93 Z1493 93),Z6514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z7711 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3472⟩,⟨⟨(R Z957 u17 17),(R (R Z5505 u63 63) u127 127),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u36 Z1819 36),(R Z6672 u64 64),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2604 113),Z3738⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4910 u12 12) u76 76),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1203,Z6178,Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z7311,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2872⟩,⟨⟨Z353,(R (R Z5022 u12 12) u76 76),Z353,Z353⟩,⟨Z1384,Z6408,Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u100 100),Z7555,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5320,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z6550,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2456 u64 64),Z7755,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3536⟩,⟨⟨Z990,(R (R Z5752 u63 63) u127 127),Z990,Z990⟩,⟨Z1925,Z6950,Z1925,Z1925⟩,(R Z2676 u124 124),Z3827⟩⟩,⟨⟨⟨Z247,(R (R Z4935 u12 12) u76 76),Z247,Z247⟩,⟨Z1220,Z6214,Z1220,Z1220⟩,⟨Z2170,Z7381,Z2170,Z2170⟩,Z2942⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R (R Z5056 u12 12) u63 63) u76 76) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1413,Z6444,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z7635 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩,⟨⟨Z776,Z5357,Z776,Z776⟩,⟨(R u29 Z1567 29),Z6586,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7808,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨(R u68 Z1035 68),Z6050,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1963,Z7054,Z1963,Z1963⟩,Z2757,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4737 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1076 93),Z6066,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,Z7085,Z1971,Z1971⟩,Z2772⟩,⟨⟨Z268,(R (R Z4943 u12 12) u76 76),Z268,Z268⟩,⟨Z1226,Z6242,Z1226,Z1226⟩,⟨Z2177,(R Z7489 u88 88),Z2177,Z2177⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z441 65),Z5074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1422 60),(R Z6456 u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),(R Z7647 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3331⟩,⟨⟨(R u16 Z786 16),(R (R Z5414 u63 63) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1591 93),Z6602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z7821,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4770,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1131,Z6106,Z1131,Z1131⟩,⟨(R u39 Z2033 39),Z7138,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u39 Z2803 39)⟩,⟨⟨Z291,(R (R Z4968 u12 12) u76 76),Z291,Z291⟩,⟨Z1323,Z6280,Z1323,Z1323⟩,⟨Z2218,Z7513,Z2218,Z2218⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z507 u76 76),(R (R Z5192 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z6490 u64 64) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨Z921,(R (R Z5453 u63 63) u127 127),Z921,Z921⟩,⟨Z1756,Z6636,Z1756,Z1756⟩,Z2575,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4822,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z6142,Z1187,Z1187⟩,⟨Z2071,(R Z7232 u88 88),Z2071,Z2071⟩,Z2856⟩,⟨⟨Z331,(R (R Z4996 u12 12) u76 76),Z331,Z331⟩,⟨Z1356,Z6378,Z1356,Z1356⟩,⟨Z2241,(R Z7538 u64 64),Z2241,Z2241⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z558,(R (R Z5257 u63 63) u127 127),Z558,Z558⟩,⟨(R u93 Z1499 93),Z6528,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7720,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3495⟩,⟨⟨Z967,Z5633,Z967,Z967⟩,⟨(R u36 Z1826 36),(R Z6688 u64 64),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u113 Z2615 113),Z3761⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R (R Z4919 u12 12) u76 76),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1208,(R Z6188 u88 88),Z1208,Z1208⟩,⟨Z2136,Z7317,Z2136,Z2136⟩,Z2883⟩,⟨⟨(R u16 Z362 16),(R (R Z5037 u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1393,Z6418,Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R Z7576 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3208⟩,⟨⟨(R Z719 u80 80),Z5328,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),Z6560,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2483 u80 80),Z7776,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3546⟩,⟨⟨Z1000,(R (R Z5852 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1943,(R Z6975 u88 88),Z1943,Z1943⟩,(R u49 Z2682 49),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4742 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),Z6074,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1975,Z7089,Z1975,Z1975⟩,Z2776⟩,⟨⟨Z276,(R (R (R (R Z4951 u12 12) u63 63) u76 76) u127 127),Z276,Z276⟩,⟨(R u93 Z1281 93),Z6254,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,Z7495,Z2183,Z2183⟩,Z2989⟩,⟨⟨Z459,Z5089,Z459,Z459⟩,⟨(R Z1434 u12 12),(R Z6464 u88 88),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2323 109),(R Z7660 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u16 Z793 16),Z5425,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1628 u64 64),Z6610,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R Z7832 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),Z6120,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 (R u36 Z2037 36) 39),Z7152,(R u39 (R u36 Z2037 36) 39),(R u39 (R u36 Z2037 36) 39)⟩,(R Z2835 u127 127)⟩,⟨⟨Z295,(R (R Z4975 u12 12) u76 76),Z295,Z295⟩,⟨Z1330,Z6352,Z1330,Z1330⟩,⟨Z2222,Z7519,Z2222,Z2222⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z512,Z5202,Z512,Z512⟩,⟨(R u93 Z1486 93),Z6498,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z7689,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R Z930 u81 81),Z5477,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6652 u64 64),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u49 Z2579 49),Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4855,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1193,Z6150,Z1193,Z1193⟩,⟨(R (R Z2079 u100 100) u103 103),Z7280,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R Z2864 u64 64)⟩,⟨⟨Z343,(R (R (R (R Z5001 u12 12) u63 63) u76 76) u127 127),Z343,Z343⟩,⟨Z1360,Z6388,Z1360,Z1360⟩,⟨(R u36 Z2247 36),Z7542,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z562 u76 76),(R (R Z5309 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z6536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7731 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3503⟩,⟨⟨Z979,(R (R Z5649 u63 63) u127 127),Z979,Z979⟩,⟨(R u36 Z1835 36),(R Z6700 u64 64),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2628,Z3773⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4923 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1212,Z6198,Z1212,Z1212⟩,⟨Z2157,Z7360,Z2157,Z2157⟩,(R Z2891 u88 88)⟩,⟨⟨Z369,(R (R Z5042 u12 12) u76 76),Z369,Z369⟩,⟨Z1406,Z6426,Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z7612,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3306⟩,⟨⟨Z724,Z5340,Z724,Z724⟩,⟨(R u93 Z1535 93),Z6572,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2487 u80 80),Z7789,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3564⟩,⟨⟨(R u68 Z1018 68),(R (R Z5871 u63 63) u127 127),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1951,Z6986,Z1951,Z1951⟩,(R u113 Z2719 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4749 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1107,Z6082,Z1107,Z1107⟩,⟨(R u39 Z1987 39),(R Z7106 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2781⟩,⟨⟨Z283,(R (R Z4957 u12 12) u76 76),Z283,Z283⟩,⟨(R u93 Z1293 93),Z6262,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R Z7503 u88 88),Z2187,Z2187⟩,(R Z2994 u124 124)⟩,⟨⟨Z491,Z5125,Z491,Z491⟩,⟨Z1450,(R Z6472 u88 88),Z1450,Z1450⟩,⟨(R u109 Z2328 109),(R Z7664 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3375⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z5430 u63 63) u127 127),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R Z1655 u80 80),Z6620,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z7844,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1149,Z6128,Z1149,Z1149⟩,⟨(R u36 Z2041 36),(R Z7169 u64 64),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z299,(R (R Z4982 u12 12) u76 76),Z299,Z299⟩,⟨Z1344,Z6362,Z1344,Z1344⟩,⟨Z2230,Z7525,Z2230,Z2230⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z536 u12 12),Z5210,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z6508,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z7704 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3469⟩,⟨⟨(R Z934 u81 81),(R (R Z5493 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6660,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u49 Z2591 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4907 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z6164,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),(R Z7308 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2868⟩,⟨⟨(R Z350 u103 103),(R (R Z5008 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1380,(R Z6402 u88 88),Z1380,Z1380⟩,⟨(R u60 (R u36 Z2256 36) 60),Z7546,(R u60 (R u36 Z2256 36) 60),(R u60 (R u36 Z2256 36) 60)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5315,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6544,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7744,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3530⟩,⟨⟨(R Z986 u81 81),(R (R Z5697 u63 63) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u109 Z1906 109),Z6915,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2661,Z3816⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4931 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,Z6208,Z1216,Z1216⟩,⟨Z2164,Z7370,Z2164,Z2164⟩,(R u113 Z2927 113)⟩,⟨⟨Z383,(R (R (R (R Z5050 u12 12) u63 63) u76 76) u127 127),Z383,Z383⟩,⟨Z1410,Z6434,Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R Z7629 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z772 u80 80),Z5350,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z6580,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z7804,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩,⟨⟨(R u68 Z1029 68),Z6040,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1960,Z7010,Z1960,Z1960⟩,Z2749,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,Z6090,Z1117,Z1117⟩,⟨(R u39 Z2001 39),(R Z7116 u88 88),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2785⟩,⟨⟨Z287,(R (R Z4962 u12 12) u76 76),Z287,Z287⟩,⟨Z1309,Z6272,Z1309,Z1309⟩,⟨Z2198,(R Z7507 u88 88),Z2198,Z2198⟩,Z2999⟩,⟨⟨Z503,Z5185,Z503,Z503⟩,⟨(R u29 Z1470 29),(R Z6478 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R Z7674 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3395⟩,⟨⟨(R Z905 u17 17),Z5439,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1712,(R Z6628 u64 64),Z1712,Z1712⟩,(R u113 Z2555 113),Z3674⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4809,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z6134,Z1167,Z1167⟩,⟨Z2046,Z7207,Z2046,Z2046⟩,Z2846⟩,⟨⟨(R u39 Z320 39),(R (R Z4989 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1349,Z6370,Z1349,Z1349⟩,⟨Z2237,Z7534,Z2237,Z2237⟩,(R u60 Z3066 60)⟩,⟨⟨Z554,(R (R Z5234 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1494 93),Z6516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z7712,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3488⟩,⟨⟨(R Z958 u17 17),(R (R Z5508 u63 63) u127 127),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u36 Z1820 36),Z6674,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u113 Z2605 113),Z3739⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4912 u12 12) u76 76),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1204,Z6180,Z1204,Z1204⟩,⟨(R u109 Z2121 109),Z7312,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2874⟩,⟨⟨(R u16 Z355 16),(R (R Z5025 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1385,Z6410,Z1385,Z1385⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7556 u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3182 u64 64)⟩,⟨⟨Z671,Z5321,Z671,Z671⟩,⟨(R u93 Z1527 93),Z6552,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2466,Z7757,Z2466,Z2466⟩,Z3538⟩,⟨⟨Z993,(R (R Z5801 u63 63) u127 127),Z993,Z993⟩,⟨Z1930,Z6951,Z1930,Z1930⟩,(R Z2677 u100 100),Z3829⟩⟩,⟨⟨⟨Z261,(R (R (R (R Z4936 u12 12) u63 63) u76 76) u127 127),Z261,Z261⟩,⟨Z1221,Z6222,Z1221,Z1221⟩,⟨Z2173,Z7386,Z2173,Z2173⟩,Z2946⟩,⟨⟨Z406,Z5057,Z406,Z406⟩,⟨Z1414,(R Z6448 u64 64),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z7636 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3318⟩,⟨⟨(R u16 Z779 16),Z5358,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1580 93),Z6588,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z7809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3585⟩,⟨⟨(R Z1037 u88 88),(R Z6054 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1966,(R Z7056 u88 88),Z1966,Z1966⟩,Z2762,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4738 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1077 93),Z6068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,Z7086,Z1972,Z1972⟩,Z2773⟩,⟨⟨Z270,(R (R Z4946 u12 12) u76 76),Z270,Z270⟩,⟨Z1227,(R Z6246 u88 88),Z1227,Z1227⟩,⟨Z2178,Z7492,Z2178,Z2178⟩,Z2965⟩,⟨⟨(R u65 Z446 65),Z5076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R Z6458 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R Z7652 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R u16 Z787 16),(R (R Z5417 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),Z6604,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z7825,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4773,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1140,Z6108,Z1140,Z1140⟩,⟨(R u39 Z2034 39),Z7139,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2817⟩,⟨⟨Z292,(R (R Z4970 u12 12) u76 76),Z292,Z292⟩,⟨Z1327,Z6284,Z1327,Z1327⟩,⟨Z2219,Z7514,Z2219,Z2219⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z508 u76 76),Z5194,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z6492 u64 64) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R Z7682 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨Z926,Z5455,Z926,Z926⟩,⟨(R (R Z1759 u97 97) u100 100),Z6640,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u49 Z2576 49),Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4825 u63 63) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1190,Z6144,Z1190,Z1190⟩,⟨Z2072,(R Z7235 u88 88),Z2072,Z2072⟩,Z2859⟩,⟨⟨Z332,(R (R Z4997 u12 12) u76 76),Z332,Z332⟩,⟨Z1357,Z6380,Z1357,Z1357⟩,⟨Z2242,Z7539,Z2242,Z2242⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z559 u76 76),(R (R Z5267 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,(R Z6530 u64 64),Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z7721,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3498⟩,⟨⟨Z968,(R (R Z5637 u63 63) u127 127),Z968,Z968⟩,⟨(R u36 Z1829 36),Z6692,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u113 Z2616 113),Z3762⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R (R Z4920 u12 12) u63 63) u76 76) u127 127),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1209,Z6192,Z1209,Z1209⟩,⟨Z2150,Z7318,Z2150,Z2150⟩,(R Z2888 u88 88)⟩,⟨⟨Z363,(R (R Z5038 u12 12) u76 76),Z363,Z363⟩,⟨Z1394,Z6420,Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R (R Z7577 u64 64) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3209⟩,⟨⟨(R Z720 u80 80),Z5329,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z6564,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2484 u80 80),Z7782,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3547⟩,⟨⟨Z1002,(R (R Z5862 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1945,(R Z6976 u88 88),Z1945,Z1945⟩,(R u113 Z2708 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4745 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z6076,Z1095,Z1095⟩,⟨Z1976,Z7091,Z1976,Z1976⟩,Z2778⟩,⟨⟨Z277,(R (R Z4952 u12 12) u76 76),Z277,Z277⟩,⟨(R u93 Z1286 93),Z6256,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R Z7500 u64 64),Z2184,Z2184⟩,Z2991⟩,⟨⟨Z478,Z5093,Z478,Z478⟩,⟨Z1440,(R Z6466 u88 88),Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R Z7661 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3341⟩,⟨⟨(R u16 Z797 16),Z5426,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1645,Z6612,Z1645,Z1645⟩,⟨(R u49 Z2532 49),Z7833,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4788,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),(R Z6122 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2038 39),Z7156,(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R Z2836 u103 103)⟩,⟨⟨Z296,(R (R (R (R Z4978 u12 12) u63 63) u76 76) u127 127),Z296,Z296⟩,⟨Z1333,(R Z6354 u88 88),Z1333,Z1333⟩,⟨Z2223,Z7522,Z2223,Z2223⟩,(R Z3051 u127 127)⟩,⟨⟨Z531,Z5204,Z531,Z531⟩,⟨(R u93 Z1487 93),Z6500,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R Z7696 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3463⟩,⟨⟨(R Z931 u81 81),Z5479,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6654,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,(R u49 Z2586 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4897 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z6152,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2080 u103 103),Z7285,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R Z2865 u64 64)⟩,⟨⟨Z347,(R (R Z5003 u12 12) u76 76),Z347,Z347⟩,⟨Z1368,Z6392,Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z7543,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z563 u76 76),(R (R Z5312 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),Z6538,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z7732 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3505⟩,⟨⟨Z980,(R (R Z5652 u63 63) u127 127),Z980,Z980⟩,⟨(R u36 (R Z1843 u4 4) 36),Z6704,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,(R u60 (R u36 Z2645 36) 60),Z3810⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4924 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,Z6200,Z1213,Z1213⟩,⟨Z2159,Z7362,Z2159,Z2159⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z373 16),(R (R Z5043 u12 12) u76 76),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1407,Z6428,Z1407,Z1407⟩,⟨(R u45 Z2305 45),Z7616,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3310⟩,⟨⟨(R u16 Z729 16),Z5341,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1536 93),Z6574,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z7794,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩,⟨⟨(R u68 Z1023 68),Z6030,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1954,Z6993,Z1954,Z1954⟩,(R u113 Z2726 113),Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),Z35,Z35⟩,⟨Z1108,Z6084,Z1108,Z1108⟩,⟨(R u39 Z1996 39),(R Z7110 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2782⟩,⟨⟨Z284,(R (R Z4959 u12 12) u76 76),Z284,Z284⟩,⟨(R u93 Z1299 93),Z6264,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R Z7504 u88 88),Z2188,Z2188⟩,(R Z2995 u124 124)⟩,⟨⟨Z492,(R (R Z5126 u63 63) u127 127),Z492,Z492⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6473 u88 88),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7667 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z5432,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6622,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z7846,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4801,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z6130,Z1154,Z1154⟩,⟨(R u36 Z2042 36),Z7174,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2840⟩,⟨⟨Z300,(R (R Z4984 u12 12) u76 76),Z300,Z300⟩,⟨Z1345,Z6364,Z1345,Z1345⟩,⟨Z2231,Z7531,Z2231,Z2231⟩,(R u60 Z3060 60)⟩,⟨⟨Z538,Z5217,Z538,Z538⟩,⟨(R u93 Z1491 93),Z6510,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z7706,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3470⟩,⟨⟨Z936,(R (R Z5498 u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1815 u97 97) u100 100),Z6664,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u113 Z2602 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4908 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),(R Z6166 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),Z7309,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2869⟩,⟨⟨(R Z351 u103 103),(R (R Z5010 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1381,(R Z6404 u88 88),Z1381,Z1381⟩,⟨(R u60 (R u36 Z2259 36) 60),Z7549,(R u60 (R u36 Z2259 36) 60),(R u60 (R u36 Z2259 36) 60)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5316,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6546,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z7745,Z2435,Z2435⟩,Z3531⟩,⟨⟨(R Z988 u81 81),(R (R Z5707 u63 63) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6920 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2667,Z3823⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4932 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1217,Z6210,Z1217,Z1217⟩,⟨Z2165,Z7371,Z2165,Z2165⟩,(R u113 Z2933 113)⟩,⟨⟨(R u68 Z386 68),(R (R Z5052 u12 12) u76 76),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1411,Z6436,Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z7633 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3314 u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z5351 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z6582,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z7805,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3578⟩,⟨⟨Z1030,Z6046,Z1030,Z1030⟩,⟨Z1961,Z7029,Z1961,Z1961⟩,Z2750,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,Z6092,Z1119,Z1119⟩,⟨Z2030,(R (R Z7117 u64 64) u88 88),Z2030,Z2030⟩,Z2786⟩,⟨⟨Z288,(R (R Z4964 u12 12) u76 76),Z288,Z288⟩,⟨Z1316,Z6274,Z1316,Z1316⟩,⟨Z2199,(R Z7509 u88 88),Z2199,Z2199⟩,(R u60 Z3009 60)⟩,⟨⟨Z504,(R (R Z5186 u63 63) u127 127),Z504,Z504⟩,⟨(R u29 Z1471 29),(R Z6480 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z7675 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3413⟩,⟨⟨(R Z906 u17 17),Z5441,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u36 Z1723 36),Z6630,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2556 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4815,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,Z6136,Z1169,Z1169⟩,⟨(R u36 Z2047 36),(R Z7227 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2847⟩,⟨⟨Z321,(R (R (R (R Z4990 u12 12) u63 63) u76 76) u127 127),Z321,Z321⟩,⟨Z1353,Z6372,Z1353,Z1353⟩,⟨Z2238,Z7535,Z2238,Z2238⟩,(R u60 Z3067 60)⟩,⟨⟨Z555,Z5247,Z555,Z555⟩,⟨(R u93 Z1495 93),Z6518,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2381,Z7714,Z2381,Z2381⟩,Z3489⟩,⟨⟨(R Z959 u17 17),Z5521,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u36 Z1821 36),Z6676,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2612 113),Z3756⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R (R Z4915 u12 12) u76 76),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1205,Z6182,Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z7313,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2877⟩,⟨⟨Z356,(R (R Z5027 u12 12) u76 76),Z356,Z356⟩,⟨Z1388,Z6412,Z1388,Z1388⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7559,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3183⟩,⟨⟨(R u16 Z682 16),Z5322,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1528 93),Z6554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2467,Z7761,Z2467,Z2467⟩,Z3540⟩,⟨⟨Z994,Z5845,Z994,Z994⟩,⟨Z1936,(R Z6971 u88 88),Z1936,Z1936⟩,(R (R Z2678 u100 100) u124 124),Z3830⟩⟩,⟨⟨⟨Z262,(R (R Z4937 u12 12) u76 76),Z262,Z262⟩,⟨Z1223,Z6224,Z1223,Z1223⟩,⟨Z2174,Z7390,Z2174,Z2174⟩,(R u60 Z2947 60)⟩,⟨⟨(R u1 Z408 1),Z5062,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,(R Z6450 u88 88),Z1415,Z1415⟩,⟨(R u109 Z2316 109),(R Z7637 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3319⟩,⟨⟨(R u16 Z780 16),(R (R Z5402 u63 63) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1581 93),Z6592,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7810,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3589⟩,⟨⟨Z1042,(R Z6056 u88 88),Z1042,Z1042⟩,⟨Z1967,Z7082,Z1967,Z1967⟩,Z2763,(R (R Z4733 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4739 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z6070,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,Z7087,Z1973,Z1973⟩,Z2774⟩,⟨⟨Z273,(R (R Z4948 u12 12) u76 76),Z273,Z273⟩,⟨Z1254,(R Z6248 u88 88),Z1254,Z1254⟩,⟨Z2179,Z7493,Z2179,Z2179⟩,Z2978⟩,⟨⟨(R u65 Z447 65),(R (R Z5087 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1428 60),(R Z6460 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2321 109),(R Z7655 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3335⟩,⟨⟨(R u16 Z791 16),Z5420,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1606,Z6606,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z7830,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4784,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1142 u88 88),Z6114,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 (R u36 Z2035 36) 39),Z7145,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,Z2820⟩,⟨⟨Z293,(R (R Z4972 u12 12) u76 76),Z293,Z293⟩,⟨Z1328,(R Z6292 u64 64),Z1328,Z1328⟩,⟨Z2220,Z7515,Z2220,Z2220⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z509 u76 76),Z5196,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),Z6494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z7683 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨Z927,(R (R Z5463 u63 63) u127 127),Z927,Z927⟩,⟨(R (R Z1760 u97 97) u100 100),Z6644,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R u49 Z2577 49),Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1191,Z6146,Z1191,Z1191⟩,⟨Z2076,Z7269,Z2076,Z2076⟩,(R Z2861 u64 64)⟩,⟨⟨Z334,(R (R Z4998 u12 12) u76 76),Z334,Z334⟩,⟨Z1358,Z6382,Z1358,Z1358⟩,⟨Z2243,Z7540,Z2243,Z2243⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z560 u76 76),(R (R Z5302 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R Z6532 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7725,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3500⟩,⟨⟨Z969,Z5645,Z969,Z969⟩,⟨(R u36 Z1830 36),Z6695,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u113 Z2617 113),Z3763⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R (R Z4921 u12 12) u76 76),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1210,Z6194,Z1210,Z1210⟩,⟨Z2151,(R Z7335 u88 88),Z2151,Z2151⟩,(R Z2889 u88 88)⟩,⟨⟨(R u16 Z367 16),(R (R Z5040 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1395,Z6422,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z7599,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3304⟩,⟨⟨(R Z721 u80 80),Z5331,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1533 93),(R Z6568 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),Z7783,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3548⟩,⟨⟨Z1007,(R (R Z5865 u63 63) u127 127),Z1007,Z1007⟩,⟨Z1946,(R Z6978 u88 88),Z1946,Z1946⟩,(R u113 Z2713 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4746 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,Z6078,Z1096,Z1096⟩,⟨(R u39 Z1983 39),Z7092,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2779⟩,⟨⟨Z281,(R (R Z4953 u12 12) u76 76),Z281,Z281⟩,⟨(R u93 Z1287 93),Z6258,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R Z7501 u88 88),Z2185,Z2185⟩,Z2992⟩,⟨⟨(R Z480 u12 12),(R (R Z5101 u63 63) u127 127),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1441,(R Z6468 u88 88),Z1441,Z1441⟩,⟨(R u109 Z2325 109),(R Z7662 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3372⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z5427,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6614,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z7835,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4798 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),(R Z6124 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2039 39),Z7163,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z297,(R (R Z4979 u12 12) u76 76),Z297,Z297⟩,⟨Z1335,(R Z6356 u88 88),Z1335,Z1335⟩,⟨Z2224,Z7523,Z2224,Z2224⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z533 u12 12),(R (R Z5207 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),Z6502,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z7697,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3464⟩,⟨⟨(R Z932 u81 81),(R (R Z5480 u63 63) u127 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6656,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u49 Z2588 49),Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4904 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z6154,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z7291 u64 64),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z348 u103 103),(R (R Z5006 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1369,Z6396,Z1369,Z1369⟩,⟨(R u60 (R u36 Z2250 36) 60),Z7544,(R u60 (R u36 Z2250 36) 60),(R u60 (R u36 Z2250 36) 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5313,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z6540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z7739,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3527⟩,⟨⟨(R Z983 u81 81),Z5661,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6708 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u60 Z2646 60),Z3811⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4926 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1214,Z6202,Z1214,Z1214⟩,⟨Z2160,Z7363,Z2160,Z2160⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z376 u4 4),(R (R (R (R Z5046 u12 12) u63 63) u76 76) u127 127),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1408,Z6430,Z1408,Z1408⟩,⟨(R u45 Z2307 45),(R Z7622 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z750,Z5345,Z750,Z750⟩,⟨(R u29 Z1554 29),Z6576,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7801,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3572⟩,⟨⟨Z1024,Z6034,Z1024,Z1024⟩,⟨Z1956,Z7001,Z1956,Z1956⟩,Z2734,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,Z6086,Z1111,Z1111⟩,⟨(R u39 Z1998 39),(R Z7113 u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2783⟩,⟨⟨Z285,(R (R Z4960 u12 12) u76 76),Z285,Z285⟩,⟨(R Z1304 u81 81),Z6268,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,(R Z7505 u88 88),Z2189,Z2189⟩,(R Z2996 u124 124)⟩,⟨⟨Z495,(R (R Z5147 u63 63) u127 127),Z495,Z495⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6474 u88 88),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7668 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3385⟩,⟨⟨Z883,Z5434,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z6624,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z7848 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z4802,Z88,Z88⟩,⟨Z1155,Z6131,Z1155,Z1155⟩,⟨Z2044,(R Z7203 u88 88),Z2044,Z2044⟩,Z2841⟩,⟨⟨(R u39 Z309 39),(R (R Z4986 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1347,Z6366,Z1347,Z1347⟩,⟨Z2235,Z7532,Z2235,Z2235⟩,(R u60 Z3061 60)⟩,⟨⟨Z550,(R (R Z5221 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1492 93),Z6512,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z7709,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3471⟩,⟨⟨Z941,(R (R Z5502 u63 63) u127 127),Z941,Z941⟩,⟨(R (R Z1817 u97 97) u103 103),Z6668,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2603 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4909 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,(R Z6168 u64 64),Z1202,Z1202⟩,⟨(R u109 Z2115 109),Z7310,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2871⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5011 u12 12) u63 63) u76 76) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1383,Z6406,Z1383,Z1383⟩,⟨Z2269,Z7552,Z2269,Z2269⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6548,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2453 16),Z7746,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3533⟩,⟨⟨Z989,(R (R Z5724 u63 63) u127 127),Z989,Z989⟩,⟨Z1924,(R Z6947 u88 88),Z1924,Z1924⟩,(R (R Z2675 u100 100) u124 124),Z3826⟩⟩,⟨⟨⟨Z244,(R (R Z4933 u12 12) u76 76),Z244,Z244⟩,⟨Z1218,Z6212,Z1218,Z1218⟩,⟨Z2166,Z7377,Z2166,Z2166⟩,(R u113 Z2934 113)⟩,⟨⟨(R u68 Z392 68),(R (R (R (R Z5053 u12 12) u63 63) u76 76) u127 127),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1412,Z6440,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z7634 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z774 u80 80),Z5352,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z6584,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z7806,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3579⟩,⟨⟨(R u68 Z1031 68),Z6048,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1962,Z7039,Z1962,Z1962⟩,Z2754,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4767 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,Z6096,Z1121,Z1121⟩,⟨(R u39 (R u36 Z2031 36) 39),Z7126,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,Z2787⟩,⟨⟨Z289,(R (R (R (R Z4965 u12 12) u63 63) u76 76) u127 127),Z289,Z289⟩,⟨Z1321,Z6276,Z1321,Z1321⟩,⟨Z2209,(R Z7510 u88 88),Z2209,Z2209⟩,Z3041⟩,⟨⟨Z505,Z5188,Z505,Z505⟩,⟨(R u29 Z1473 29),(R Z6484 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3417⟩,⟨⟨(R Z907 u17 17),(R (R Z5442 u63 63) u127 127),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1737 u33 33),Z6632,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2557 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4817,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,Z6138,Z1172,Z1172⟩,⟨Z2050,(R Z7229 u88 88),Z2050,Z2050⟩,Z2850⟩,⟨⟨Z328,(R (R Z4991 u12 12) u76 76),Z328,Z328⟩,⟨Z1354,Z6374,Z1354,Z1354⟩,⟨Z2239,Z7536,Z2239,Z2239⟩,(R u60 Z3068 60)⟩,⟨⟨Z556,Z5254,Z556,Z556⟩,⟨(R u93 Z1496 93),Z6520,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z7715,Z2382,Z2382⟩,Z3491⟩,⟨⟨(R Z960 u17 17),Z5526,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u36 Z1823 36),Z6682,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u113 Z2613 113),Z3758⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4916 u12 12) u76 76),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1206,Z6184,Z1206,Z1206⟩,⟨(R u109 Z2128 109),Z7314,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2878⟩,⟨⟨Z357,(R (R (R (R Z5028 u12 12) u63 63) u76 76) u127 127),Z357,Z357⟩,⟨Z1389,Z6414,Z1389,Z1389⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z7570 u88 88),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3195⟩,⟨⟨Z696,Z5323,Z696,Z696⟩,⟨(R u93 Z1529 93),Z6556,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2473,Z7772,Z2473,Z2473⟩,Z3543⟩,⟨⟨Z996,Z5848,Z996,Z996⟩,⟨Z1937,(R Z6972 u88 88),Z1937,Z1937⟩,(R (R Z2679 u100 100) u124 124),Z3831⟩⟩,⟨⟨⟨Z263,(R (R Z4938 u12 12) u76 76),Z263,Z263⟩,⟨Z1224,(R Z6232 u64 64),Z1224,Z1224⟩,⟨Z2175,Z7393,Z2175,Z2175⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5072 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R Z6452 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),(R Z7640 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R u16 Z781 16),(R (R Z5407 u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1582 93),Z6596,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z7815,Z2522,Z2522⟩,Z3591⟩,⟨⟨(R u29 Z1044 29),Z6062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,(R Z7083 u88 88),Z1968,Z1968⟩,Z2764,(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24555 ok24555)
