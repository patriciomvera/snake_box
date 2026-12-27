import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 8560181045397803286550) (lf 57349)) (node (lf 8412526040113556504708) (lf 6715326495137909162008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304816) (lf 9371954891426951331886) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449976939) (lf 1044931880975925296) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 1144003925751349272) (lf 891803990382542886) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 9371657643955939688476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 8855401031261475225664) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722499121) (lf 1130538762238869612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840616371656237074) (lf 963877534184423468) (lf 936856483223175236) (lf 83418980840616371656237074)) (node (lf 8929043885775664726162) (lf 6420241643651337650206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778267) (lf 1130512367248523272) (lf 778267) (lf 778267)) (node (lf 2015476) (lf 8707908112678497615880) (lf 2015476) (lf 2015476))) (node (node (lf 3825410069) (lf 954875276826345539) (lf 3825410069) (lf 3825410069)) (node (lf 1548443) (lf 9372026940224896368670) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 1130534357884059662) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 738668412804562958) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3277175) (lf 9002758795676143108132) (lf 1335443)) (node (lf 3825524745) (lf 95667712540696) (lf 3825524745) (lf 3825524745)) (node (lf 11953940561512599404548) (lf 123157382692916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104127639725) (lf 138004279394360) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707914) (lf 963877533110681628) (lf 1071947979370119206) (lf 918828892453707914)) (node (lf 105015240155279) (lf 7822203199355556839452) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353741) (lf 9298113888429124780108) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 6493893499862860808200) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136348821) (lf 819754099167117364) (lf 117110136348821) (lf 117110136348821)) (node (lf 846776247694688404) (lf 8855220868584682405918) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956932425629850) (lf 1130481581190922252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 738667308461096972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 8855301941074556616748) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 137998776074262) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 1071934784022183950) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 1062939679261130788) (lf 13221666949)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1130533261996294212) (lf 1957999) (lf 1957999))) (node (node (lf 3288457229) (lf 864780749256523806) (lf 8707800048277673082928) (lf 3288457229)) (node (lf 4362477615) (lf 7527091322972686172188) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 131956428636256) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 738665109437841416) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546408279848181766) (lf 963877534855512118) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730988573316399126) (lf 9371765731446508404766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832804045) (lf 936833944040112140) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 882782497342423052) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459918) (lf 1080981571400237142) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091037) (lf 9298113870836938735660) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 90170355810340) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 747678905762365460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 918817891968114712) (lf 1044925282094219300) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 8855401009271242670104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7181279307) (lf 112163071557696) (lf 7181279307) (lf 7181279307)) (node (lf 1144045712696983726) (lf 1062963871671484496) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5436219401) (lf 1134996726899245086) (lf 1098987168514752568) (lf 5436219401)) (node (lf 132503030849709) (lf 117658213859356) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917328870719638) (lf 698136016694919176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 7231916385199915925512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 963875884313002048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 17114587351) (lf 738675560569667598) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 666610813934665742) (lf 3514795) (lf 3514795))) (node (node (lf 794649) (lf 5829873772398985314328) (lf 794649) (lf 794649)) (node (lf 17114341567) (lf 8265006131814288850990) (lf 17114341567) (lf 17114341567)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 8781541973183208931348) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 9076861016248450646038) (lf 1106053)) (node (lf 819750800901554310) (lf 7822131139562495524888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1071953478740197424) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 774708756574732316) (lf 1098969576328593446) (lf 5167751181)) (node (lf 61026184060943) (lf 7084324429206577840156) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 9298239982621621616704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225344864161882050265136) (lf 130850474541083) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 99516071190675) (lf 1144021519279570988) (lf 9076861042636729712710) (lf 99516071190675)) (node (lf 64325255864371) (lf 94568603549726) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810635) (lf 1130531058946473992) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 1062924287440945160) (lf 1024123) (lf 1024123))) (node (node (lf 84122774184073) (lf 1135019269370642508) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 7527082324569524437036) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 792718756500865044) (lf 1892581) (lf 1892581)) (node (lf 3375401) (lf 8560036925811680657422) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 3288637449) (lf 9371729699350954491928) (lf 3288637449) (lf 3288637449)) (node (lf 15369543813) (lf 7896161325630509187124) (lf 15369543813) (lf 15369543813)) (node (lf 139104396091597) (lf 138004682096696) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154370575) (lf 1080971123422527516) (lf 1044931877552980016) (lf 3154370575)) (node (lf 131403384938639) (lf 9297942725255005323292) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 9298167931624653324364) (lf 14430150867) (lf 14430150867)) (node (lf 8892402629997261095088) (lf 8781289765007005958152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7822230220957885309074) (lf 12080144436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675319459988) (lf 7527082316872943042590) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389402717) (lf 738667312957390860) (lf 8389402717) (lf 8389402717)) (node (lf 1139548160517701820) (lf 9002749775282748817420) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121506572181645) (lf 17046683715) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437)) (node (lf 3473717) (lf 8781695092272004923406) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 90168543871012) (lf 4764803079)) (node (lf 15772016811) (lf 7822338305145354944536) (lf 15772016811) (lf 15772016811)) (node (lf 15638077639) (lf 7896125297933001785398) (lf 15638077639) (lf 15638077639)) (node (lf 140203907735787) (lf 107760730013723) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435940873) (lf 918821190502998046) (lf 9076843016143592292400) (lf 5435940873)) (node (lf 7583703087) (lf 9297978754052024352796) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364932) (lf 139654083887216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101521842143284) (lf 8707601867903835865096) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 87421443301511) (lf 1080971125167358006) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968320663) (lf 8265006123018195828766) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 1062934733606715404) (lf 14832738461) (lf 14832738461)) (node (lf 70927023743073) (lf 1071933684510556172) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 4362330141) (lf 1080987066810892384) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 9298167914032467279916) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1062939680603734052) (lf 1122313)) (node (lf 130303739125901) (lf 9372026936926361485336) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 9298077853035035983936) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946257) (lf 1130538760359821392) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 1144021518340046878) (lf 114357799878712) (lf 1543675923)) (node (lf 131953275027628) (lf 139648446742556) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510272597) (lf 698140414741495816) (lf 6510272597) (lf 6510272597)) (node (lf 16577880247) (lf 8707655911099364409352) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900678) (lf 1008913531800387648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 139648580960286) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1130500273023090702) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 675618013189423118) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 7896125293534955274286) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 1071947981182058534) (lf 16040911015) (lf 16040911015)) (node (lf 3178841) (lf 6493992586751244533782) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 6494001601647080685604) (lf 1597573)) (node (lf 8486322024707295297670) (lf 9297870665461944008728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 1130538758212337712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 810737553593761820) (lf 9002902911963730853926) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 7895981168451274506268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 117661435084876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 6051162634893771505672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657349) (lf 11677491246) (lf 9076861061328427384936) (lf 86321931657349)) (node (lf 64325255864341) (lf 9297933719155262193694) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 8781289767206029213708) (lf 2056435) (lf 2056435))) (node (node (lf 84122707067016) (lf 14227767363) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056371) (lf 7527091331768779194412) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 1130517865612050452) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 792711603501269006) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 8781442902787499622436) (lf 9463472261)) (node (lf 7046733833) (lf 8264952076524132401176) (lf 7046733833) (lf 7046733833)) (node (lf 1468229559387742274) (lf 9371900851529957670964) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 139104127590573) (lf 10402922552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 1144021518205829148) (lf 96765613637680) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 7527082315773431414812) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 9002677715489687502856) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 8855247890182446678046) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820701) (lf 792718755963994124) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 747674507715854348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990895282651873420) (lf 963886881576763476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 9371864818334892130348) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1130537656955863062) (lf 7315693637) (lf 7315693637)) (node (lf 3473719) (lf 6493929535256949604372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764917767) (lf 783715955561054232) (lf 8560181053094384680996) (lf 4764917767)) (node (lf 59926403964965) (lf 116558433779736) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366537) (lf 123157516910646) (lf 14027366537) (lf 14027366537)) (node (lf 140203907735727) (lf 1130531063107223622) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106505) (lf 13087522846) (lf 1071953476928258096) (lf 106505)) (node (lf 4362477613) (lf 8265006121918684200988) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653250196) (lf 9298167937122211463254) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549861) (lf 747672308692598792) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879239) (lf 918839882200670272) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107986125593821334) (lf 112160789856286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 70926889525313) (lf 936825696897597452) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 532511) (lf 1144037461594194016) (lf 532511) (lf 532511)) (node (lf 4228309023) (lf 98967723868206) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 792724804284579878) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 9076590799171296296980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 83572078723204) (lf 963853888912908312) (lf 7305703377987562766374) (lf 83572078723204)) (node (lf 103915728511117) (lf 7084261378811794538524) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 123158187999296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 70926084202577) (lf 1130534363923857512) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 1108015258624950328) (lf 12013723795)) (node (lf 3691421747) (lf 9298113862040845713436) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054145634328) (lf 1130494775062216712) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577781975) (lf 882780298319167496) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 1135012670153392192) (lf 1677910037) (lf 1677910037)) (node (lf 1007677) (lf 9371900839435329765406) (lf 1007677) (lf 1007677)) (node (lf 1056865) (lf 891797947900542990) (lf 1056865) (lf 1056865)) (node (lf 3326231) (lf 738668407972724750) (lf 3326231) (lf 3326231))) (node (node (lf 3557138469) (lf 7822122132363240767512) (lf 3557138469) (lf 3557138469)) (node (lf 1581121) (lf 123156980039726) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 96767425577008) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 792716001547780118) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 7674593222366639472676) (lf 1597575)) (node (lf 7046750245) (lf 7822194189957278826520) (lf 7046750245) (lf 7046750245)) (node (lf 55531042086981) (lf 8855355988668131672116) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104396091627) (lf 138001997414456) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552966797) (lf 10940022812) (lf 9003074048749571244070) (lf 112711552966797)) (node (lf 97318524510375) (lf 9371720694350722990108) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965261) (lf 139651667968076) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 8707493781512778776584) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108257235077) (lf 1080971124630487086) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419804) (lf 675616913677795340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 253979) (lf 15033983072) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 7527136367765052981292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 1130534358286712852) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 8781442890692871716878) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 882795691481956388) (lf 10000375941)) (node (lf 7046897673) (lf 100065759117336) (lf 7046897673) (lf 7046897673)) (node (lf 15503909063) (lf 8855446060660679245876) (lf 15503909063) (lf 15503909063)) (node (lf 8855504637150434525356) (lf 1130517868833275972) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988614) (lf 878297595452440606) (lf 9076680886557006659632) (lf 95668115988614)) (node (lf 3288719405) (lf 8264952078723155656732) (lf 3288719405) (lf 3288719405)) (node (lf 5704818709) (lf 123159664394326) (lf 5704818709) (lf 5704818709)) (node (lf 16577880275) (lf 7674521149379438624776) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 1144013269854871604) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855654) (lf 100066161770526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 882790748511567884) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 8560081960708442816524) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 138550008840236) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 747687706351681572) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 7305649324896429572116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 864780748853870616) (lf 9076734923155465437220) (lf 11208302727)) (node (lf 59926403915789) (lf 138548666662936) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362498449544) (lf 8265096208204882935862) (lf 114362498449544) (lf 114362498449544)) (node (lf 9372026984762366017710) (lf 1130537660177088582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 663565) (lf 1008895937332641822) (lf 1062957271447273528) (lf 663565)) (node (lf 7583834161) (lf 8265060165114212745244) (lf 7583834161) (lf 7583834161)) (node (lf 7986667543) (lf 9372081019704308629600) (lf 7986667543) (lf 7986667543)) (node (lf 16443547829) (lf 8707610875103090622472) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488007) (lf 13087801408) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 8855355976573503766558) (lf 3825655861) (lf 3825655861)) (node (lf 8523603999) (lf 85221547442188) (lf 8523603999) (lf 8523603999)) (node (lf 3285391) (lf 1071933685718958092) (lf 3285391) (lf 3285391))) (node (node (lf 532509) (lf 1144046257687216240) (lf 532509) (lf 532509)) (node (lf 8523341855) (lf 7822239238048180518958) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631)) (node (lf 3260743) (lf 81372450848788) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476770955) (lf 1080971123154092056) (lf 9002803832771928522790) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 7895918118056491204636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 7896161332227578953792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722695761) (lf 1130534364192292972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004497941) (lf 11544059948) (lf 134149009473592) (lf 29139004497941)) (node (lf 12148170899) (lf 8855446047466539712540) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 137997836550152) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 1071931485487300616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677893641) (lf 1144021520621748288) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 8855446048566051340318) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101313244) (lf 1130531059349127182) (lf 15101313244) (lf 15101313244)) (node (lf 3473693) (lf 8560027918612425900046) (lf 3473693) (lf 3473693))) (node (node (lf 810742502000967812) (lf 9371648634557661675544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 96718788228421268288241712) (lf 7896161322331974303790) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908967) (lf 891809493645049904) (lf 1908967) (lf 1908967)) (node (lf 3514795) (lf 936831191234314262) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 891795198181949462) (lf 155653)) (node (lf 3691372583) (lf 7084261376612771282968) (lf 3691372583) (lf 3691372583)) (node (lf 12953567408) (lf 7084369478396991160372) (lf 12953567408) (lf 12953567408)) (node (lf 16040960235) (lf 1130531061630828592) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 1143997876692082712) (lf 936839987327336486) (lf 1155085)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 8855446067257749012544) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084153425) (lf 138004548026476) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 83418980840614172431630340) (lf 1080971124496269356) (lf 9076861041537218084932) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 6715389548831227346974) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 936833943771676680) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510779624) (lf 1044909888931430408) (lf 16510779624) (lf 16510779624))) (node (node (lf 204809) (lf 963882483530252364) (lf 204809) (lf 204809)) (node (lf 2056381) (lf 9372080983420424912926) (lf 2056381) (lf 2056381)) (node (lf 942183) (lf 1107970730014720014) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 6494001589552452780046) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3309943) (lf 747687706687225892) (lf 1597587)) (node (lf 7046897703) (lf 8264925054926368129048) (lf 7046897703) (lf 7046897703)) (node (lf 11953940565910645915652) (lf 131953475846196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 129752774836280) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046286980775231620) (lf 1008895937198424092) (lf 882802288551723056) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 7895990175650529263644) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 8855401037858544992332) (lf 16175079633) (lf 16175079633)) (node (lf 132506789224625) (lf 639585917635510280) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574692) (lf 9297942726354516951070) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 698139315498287116) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 7231862344203410636812) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 9298023798844391161900) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1130511268676403222) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 8781532962685419290638) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 1071946878650089508) (lf 13221798021)) (node (lf 11611234443) (lf 7822284261949826400280) (lf 11611234443) (lf 11611234443)) (node (lf 14027382981) (lf 8265006136212335362102) (lf 14027382981) (lf 14027382981)) (node (lf 69826572574767) (lf 1130534361507938372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435940877) (lf 864777994370547742) (lf 9076734929752535203888) (lf 5435940877)) (node (lf 401455) (lf 100066027552796) (lf 401455) (lf 401455)) (node (lf 134704470319253) (lf 138553498501216) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101522781798484) (lf 7231862342004387381256) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 87421443301523) (lf 1008906383028650038) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 7527136360068471586846) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353237) (lf 1130517865075179532) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841393) (lf 891789696731381772) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8191210140077751713934) (lf 1135024766928781398) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 8265105209906579554348) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 137999715598372) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 7305658332095684329492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 918841536568459288) (lf 8781713118765142343716) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 8855446045267516456984) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 7822338327135587500096) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 1130533262801600592) (lf 1974385) (lf 1974385))) (node (node (lf 663601) (lf 1135014319085289502) (lf 1044949469739221048) (lf 663601)) (node (lf 132504104607919) (lf 123155772080156) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 1130481580922486792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798700558169410289718) (lf 7305703361494888349704) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7895918115861830975622) (lf 963875879145463872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 123155906297886) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 747682759824424974) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 8781316789903305113614) (lf 3547567) (lf 3547567))) (node (node (lf 6510092313) (lf 6346382606463792283672) (lf 6510092313) (lf 6510092313)) (node (lf 12819292335) (lf 8855301942174068244526) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 8707800032884510294036) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1062931984022339606) (lf 1138821)) (node (lf 1035927981531652258) (lf 7895918115857467949080) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 7822284277342989189172) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 1130534360165761072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 878296495806578716) (lf 91268055498790) (lf 42334217805837)) (node (lf 61026049810471) (lf 7527046286976412385308) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 9372026958916594040896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111225898279995991998988336) (lf 134149009473563) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 9076861048134287851600) (lf 117108257235091)) (node (lf 64324987412501) (lf 7895981169550786134046) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 1062934733338279944) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 9076870015751124008968) (lf 1040507) (lf 1040507))) (node (node (lf 84122707067016) (lf 1144026466477916236) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 1130500273425743892) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 8707610878401625505806) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 7046832165) (lf 7084360455804573614104) (lf 7046832165) (lf 7046832165)) (node (lf 117111747289221) (lf 8265096207105371308084) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104396091565) (lf 138005084799032) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879698046982) (lf 1134996726765027356) (lf 1062946276330897456) (lf 9961448981879698046982)) (node (lf 7010555477762724118670) (lf 9371729701549977747484) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 9371954907919625748556) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367919390896) (lf 5534689829625983565832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7822230218758660702340) (lf 13087703092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 98966650126366) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 747674506507804684) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 9076536751577721241612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 846763051944411276) (lf 17047249022) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107757) (lf 7896125292435443646508) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1062934734277804054) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 9076861011850404134926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 734173610880778264) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 7896125281440327368728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027382921) (lf 8265060179407863906358) (lf 14027382921) (lf 14027382921)) (node (lf 132507192090799) (lf 107762542444612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 401423) (lf 918841536971112478) (lf 9003074054247129382960) (lf 401423)) (node (lf 4362477613) (lf 9371765730346996776988) (lf 4362477613) (lf 4362477613)) (node (lf 990909030104334484) (lf 139654889193596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549875) (lf 9002749773083725561864) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985504407) (lf 1135007172595253302) (lf 100615985504407) (lf 100615985504407)) (node (lf 855784546461073558) (lf 8855301933377975222302) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353181) (lf 1130533258238197772) (lf 16980353181) (lf 16980353181)) (node (lf 70927023743041) (lf 1107962482066391052) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6509813789) (lf 1080987068958376032) (lf 6509813789) (lf 6509813789)) (node (lf 4362592287) (lf 9371954890327439704108) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167)) (node (lf 3178821) (lf 7674638249566820237332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204809) (lf 954846689523687448) (lf 1098968477622763556) (lf 204809)) (node (lf 103915728511141) (lf 9372080980121890029592) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 9371864829330008408128) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946225) (lf 138002668978256) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 1062977062656868408) (lf 10134659219)) (node (lf 1080969475564880044) (lf 7896161312436369653788) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167513) (lf 738675560167014408) (lf 5839167513) (lf 5839167513)) (node (lf 17114783975) (lf 9002803816279254106120) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 1080969474624847936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 7896161313535881281566) (lf 499763) (lf 499763)) (node (lf 794719) (lf 85221681070094) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 8781325797102559870990) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 7084252369413516525592) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 8265060175009817395246) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959)) (node (lf 3211609) (lf 7674584207470803320854) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 747687701855387684) (lf 1138823)) (node (lf 3288653861) (lf 9371657641756916432920) (lf 3288653861) (lf 3288653861)) (node (lf 1663171) (lf 9371810779537410097204) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 96767426166832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 8560226090190170095654) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 8264916049926136627228) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 6493884492663606050824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339658901) (lf 13087653934) (lf 9076870070726705397868) (lf 99516339658901)) (node (lf 64324987297813) (lf 9371720695450234617886) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 1098963530357309448) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 5534689831825006821388) (lf 2056427) (lf 2056427))) (node (node (lf 10268885128) (lf 14362001475) (lf 10268885128) (lf 10268885128)) (node (lf 1400987) (lf 8264961094718503436332) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 1130531059751780372) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 7231916388498450808846) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 9002803831672416895012) (lf 10000343173)) (node (lf 3825606665) (lf 9371756720948718764056) (lf 3825606665) (lf 3825606665)) (node (lf 1468220762288046086) (lf 8265105214304626065460) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 139104127393965) (lf 16845373496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86871016292486) (lf 774706001822973982) (lf 7305793455477668479024) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 98966515908636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8929188018558074372242) (lf 131955623329876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 666607520231620616) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 1080971125033140276) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 9297969747952281223198) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 1130500272888872972) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 7305658327697637818380) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8117414155484147122316) (lf 1008922877850550356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 117659287601196) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 85222218530838) (lf 7852564549) (lf 7852564549)) (node (lf 3277113) (lf 675621316556144660) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 810737553325326360) (lf 8560226089090658467876) (lf 4765048839)) (node (lf 26941055082509) (lf 117657945423896) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637979273) (lf 131953610063926) (lf 15637979273) (lf 15637979273)) (node (lf 140203773485231) (lf 1062958374113345606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288440841) (lf 954849988058832926) (lf 1107982273947287600) (lf 3288440841)) (node (lf 62126769446957) (lf 112160655638556) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 7231871349203642138632) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782161559) (lf 918841539252813888) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220062870) (lf 7822338308443889827870) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 70926889394241) (lf 8707908114877520871436) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 794655) (lf 1144037463741677664) (lf 794655) (lf 794655)) (node (lf 8523341879) (lf 8264952088618760306734) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1130500274633703462) (lf 7986864231) (lf 7986864231)) (node (lf 3293509) (lf 891794094777892884) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 1008895936929988632) (lf 7674638259462424887334) (lf 1138699)) (node (lf 130304007577741) (lf 7526983236581629083676) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 131954281152576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 70926084202545) (lf 1130537662458789992) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14161207443) (lf 864785690951942188) (lf 129750962896952) (lf 14161207443)) (node (lf 3557187603) (lf 9371900838335818137628) (lf 3557187603) (lf 3557187603)) (node (lf 189121772027928) (lf 792718755695558664) (lf 189121772027928) (lf 189121772027928)) (node (lf 16577781943) (lf 936823494652919816) (lf 16577781943) (lf 16577781943))) (node (node (lf 204823) (lf 1135014321366990912) (lf 204823) (lf 204823)) (node (lf 516147) (lf 8855401012569777553438) (lf 516147) (lf 516147)) (node (lf 8657838161) (lf 1130512367651176462) (lf 8657838161) (lf 8657838161)) (node (lf 3375389) (lf 7231862345302922264590) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 8264843990133075312664) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 131953073193006) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621357445551800420) (lf 138000520904752) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359067) (lf 8560081966206000955414) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 8560036937906308562980) (lf 1204363)) (node (lf 3825606695) (lf 8264916047727113371672) (lf 3825606695) (lf 3825606695)) (node (lf 46734412128261) (lf 9298077846437966217268) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507057873101) (lf 114359611818040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 774704907278172292) (lf 10469531676) (lf 9076861025044543668262) (lf 774704907278172292)) (node (lf 105015240155303) (lf 6715398554930970476572) (lf 105015240155303) (lf 105015240155303)) (node (lf 7584096337) (lf 7896161338824648720460) (lf 7584096337) (lf 7584096337)) (node (lf 132507191877809) (lf 8781280757807751200776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136316053) (lf 1135002774548742190) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 7822203200455068467230) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728667) (lf 85221279006728) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419772) (lf 8707538819708075819020) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286299) (lf 16107462768) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 105564659515436) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1130494776001740822) (lf 1990891) (lf 1990891)) (node (lf 3408175) (lf 9076590795872761413646) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 891802890870915108) (lf 11074117765)) (node (lf 10920724719606016802824) (lf 7822239225953552613400) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 14430036103) (lf 9371954894725486215220) (lf 14430036103) (lf 14430036103)) (node (lf 9298240007368015970476) (lf 1044942876092203076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 810734798842003486) (lf 7674737344151785357360) (lf 783713206178758790)) (node (lf 35737416622125) (lf 9297969746852769595420) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433429) (lf 131955757547606) (lf 7852433429) (lf 7852433429)) (node (lf 16577880243) (lf 675614719486377992) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 864791194952532022) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678910) (lf 8707655913298387664908) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771350710796430) (lf 1144030862041055299) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 139649520484396) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1130494776941264932) (lf 15638241445) (lf 15638241445)) (node (lf 3473723) (lf 7674584206371291693076) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 864774695835664408) (lf 936838891037130788) (lf 13355786375)) (node (lf 90671650296583557193433100) (lf 139648178307096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127556637982856) (lf 8855446061760190873654) (lf 127556637982856) (lf 127556637982856)) (node (lf 1080995317913796782) (lf 138001997889606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5436219405) (lf 1008913529518686238) (lf 1071964470836232248) (lf 5436219405)) (node (lf 925745) (lf 8855355975473992138780) (lf 925745) (lf 925745)) (node (lf 65426780905495) (lf 9372081028500401651824) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 9002758780282980319240) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171532423) (lf 954868685058244672) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 9298077834343338311710) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 137998105575436) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 5534689832924518449166) (lf 3293443) (lf 3293443))) (node (node (lf 794653) (lf 1144046259834699888) (lf 794653) (lf 794653)) (node (lf 12953575607) (lf 8264961095818015064110) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 7674728321559367811092) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 1134990677302861848) (lf 9076590809066900946982) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8264852999531353325596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 8265096213702441074752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695729) (lf 1099008061853302892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 13087637548) (lf 8560181070686570725444) (lf 46731190542357)) (node (lf 16308936883) (lf 9298167905236374257692) (lf 16308936883) (lf 16308936883)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931)) (node (lf 16577896681) (lf 1098953083654176776) (lf 16577896681) (lf 16577896681))) (node (node (lf 3825410069) (lf 13691543628) (lf 3825410069) (lf 3825410069)) (node (lf 1564861) (lf 9298167906335885885470) (lf 1564861) (lf 1564861)) (node (lf 123709958095056) (lf 1062934733740933134) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490077) (lf 8781388847497343172622) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682631049378) (lf 6346391613663047041048) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304816) (lf 8265096203806836424750) (lf 106115624304816) (lf 106115624304816)) (node (lf 16175145189) (lf 1130512369932877872) (lf 16175145189) (lf 16175145189)) (node (lf 3309923) (lf 1071939182068695062) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 936831194455736342) (lf 155655)) (node (lf 100617059360903) (lf 7526983234382605828120) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953551024) (lf 8264961099116549947444) (lf 12953551024) (lf 12953551024)) (node (lf 15906726059) (lf 1062946279485440048) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 734173611149213724) (lf 1044926379994841126) (lf 3020136461)) (node (lf 26941189316623) (lf 6641602571436743295004) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 9298167925027583557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084153393) (lf 1130537662861443182) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 83418980840616371656237060) (lf 1135014320024813612) (lf 8707908146763358076998) (lf 83418980840616371656237060)) (node (lf 31339638579237) (lf 7084324430306089467934) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 1130517864806744072) (lf 1827037) (lf 1827037)) (node (lf 2015464) (lf 9003074032256896827400) (lf 2015464) (lf 2015464))) (node (node (lf 466969) (lf 1008918479804039244) (lf 466969) (lf 466969)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 942115) (lf 1130494775867523092) (lf 942115) (lf 942115)) (node (lf 3473695) (lf 747675607227482126) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 792723698129174564) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 8855220865286147522584) (lf 7046750217) (lf 7046750217)) (node (lf 14295867589) (lf 138550545711156) (lf 14295867589) (lf 14295867589)) (node (lf 132507057823949) (lf 138004547862584) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828892453707908) (lf 1008913529384468508) (lf 891809487940681776) (lf 918828892453707908)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430988) (lf 9371909871923351961676) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587536) (lf 8559928836122088685576) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6641530511650192507012) (lf 864790088998453300) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574676) (lf 9371729702649489375262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703804) (lf 7674584201973245181964) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946329101) (lf 16913031292) (lf 1946329101) (lf 1946329101)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 891797948437413910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 8781541969884674048014) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1098968476816965668) (lf 1105927)) (node (lf 15772000427) (lf 8265006119719660945432) (lf 15772000427) (lf 15772000427)) (node (lf 15637995717) (lf 9298023804341949300790) (lf 15637995717) (lf 15637995717)) (node (lf 69826438291503) (lf 1130537660042870852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122889) (lf 878307491057238046) (lf 936845488106897456) (lf 122889)) (node (lf 4362477615) (lf 7822239228152575868956) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 139653010145376) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781667380) (lf 7674584199774221926408) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615582834835) (lf 1008913531129298998) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418967) (lf 105563719991326) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997)) (node (lf 70927023841377) (lf 936825693676175372) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2080612377) (lf 1144031961552699459) (lf 2080612377) (lf 2080612377)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 882795697320525860) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 9002758786880050085908) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 9003074047650059616292) (lf 13355901063)) (node (lf 97318390292645) (lf 9298167903037351002136) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 1130534362313244752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457404407816) (lf 1144003926154002462) (lf 1062963868517138488) (lf 10035389090457404407816)) (node (lf 132504104607917) (lf 131951865233436) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 698139315229851656) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783987) (lf 7674638242969750470664) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900690) (lf 1008911876090232867) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 131951999451166) (lf 4362543129) (lf 4362543129)) (node (lf 17114587295) (lf 1130494775464869902) (lf 17114587295) (lf 17114587295)) (node (lf 3260687) (lf 6051207674188580175886) (lf 3260687) (lf 3260687))) (node (node (lf 794689) (lf 6420169582758764707864) (lf 794689) (lf 794689)) (node (lf 12819292319) (lf 9371810776238875213870) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 1062940781927301158) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 936830094944108564) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1098960781041369110) (lf 1204357)) (node (lf 1035923583015338118) (lf 8264852997332330070040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1098975076504469552) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 7305793449980110340134) (lf 95118293049483)) (node (lf 61026049777679) (lf 94568469331996) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 9372081002112122585152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225898279995991730552880) (lf 138005084897396) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516339626131) (lf 918841538044854318) (lf 1062963869859545168) (lf 99516339626131)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 1130533257969762312) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 6051171644292049518604) (lf 2072827) (lf 2072827))) (node (node (lf 84122707067016) (lf 1144026463994478659) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 137998641856532) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 9002758783581515202574) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 8560081973902582349860) (lf 4630683653)) (node (lf 3825508361) (lf 98966247473176) (lf 3825508361) (lf 3825508361)) (node (lf 8412670172895966150788) (lf 8855392017465150701620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057627309) (lf 135250333057080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911371) (lf 1135014318951071772) (lf 1098975073886732336) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 6715425576528734748700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 9372026965513663807564) (lf 14295916691) (lf 14295916691)) (node (lf 1085497268139327664) (lf 6493920521460625080328) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7822230220957683957892) (lf 963869282075697204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 7896017198347805163550) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 738667313292935180) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 963886879429279828) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107741) (lf 8265060173910305767468) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 1130533258909286422) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 1062927585975828494) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 711652308504789016) (lf 7674728330355460833316) (lf 4764852231)) (node (lf 1417261) (lf 8265060162915189489688) (lf 1417261) (lf 1417261)) (node (lf 15637995657) (lf 9371864823832450269238) (lf 15637995657) (lf 15637995657)) (node (lf 140203907735783) (lf 138001863671876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 663567) (lf 10940039198) (lf 9076861030542101807152) (lf 663567)) (node (lf 401453) (lf 105563585773596) (lf 401453) (lf 401453)) (node (lf 1098999269653364884) (lf 8855401042256591503444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 738665114269679624) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171548823) (lf 1144014371850010678) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161190) (lf 9298023791147809767454) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 1071941932861472780) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 8560181039900245147660) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 253977) (lf 1135030262339436640) (lf 253977) (lf 253977)) (node (lf 8523358271) (lf 9372026947921477763116) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 1107975678689460260) (lf 7986815079) (lf 7986815079)) (node (lf 3195205) (lf 8560081965106489327636) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10268778631) (lf 954852741401444376) (lf 792724797640802342) (lf 10268778631)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 116561118134336) (lf 59928820162573) (lf 59928820162573)) (node (lf 70926084202601) (lf 1062977065811017832) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 127551939608632) (lf 12013707411)) (node (lf 131954281685166) (lf 8265096193911231774748) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510272537) (lf 747672307484549128) (lf 6510272537) (lf 6510272537)) (node (lf 17114783959) (lf 9076590792574226530312) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 1080969471201927232) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 8265096195010743402526) (lf 499755) (lf 499755)) (node (lf 8657838161) (lf 882790748645785614) (lf 8657838161) (lf 8657838161)) (node (lf 3162391) (lf 6125057700878335901710) (lf 3162391) (lf 3162391))) (node (node (lf 1466531) (lf 7526974227183351070744) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 8855355985369596788782) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 1130537658029604902) (lf 16577781927) (lf 16577781927)) (node (lf 3277145) (lf 6494001593950499291158) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 7231871364596804927524) (lf 1204359)) (node (lf 3825524773) (lf 6715389545532692463640) (lf 3825524773) (lf 3825524773)) (node (lf 1728707) (lf 112162266251316) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 138000521494576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 878307490923020316) (lf 8707908129171172032550) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 8855211860285916020764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 630578718380752904) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525703317) (lf 1008901984982138926) (lf 1071986462277091436) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 6715398556030482104350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826971) (lf 1130537656016338952) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 7674512144379207122956) (lf 2072701) (lf 2072701))) (node (node (lf 10268868744) (lf 15033720928) (lf 10268868744) (lf 10268868744)) (node (lf 2056363) (lf 8855256905078282829868) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 1062934734143586324) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 7305703364793423233038) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 9076590807967389319204) (lf 11074084997)) (node (lf 7046897713) (lf 7084369463003828371480) (lf 7046897713) (lf 7046897713)) (node (lf 1468229558381068294) (lf 8855401024664405458996) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9298240007368016167116) (lf 1130512371275055172) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667109314694) (lf 878296495940796446) (lf 7674728336952530599984) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 7822230220953321111580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 138552693194836) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 6124994647185017716744) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 1135006073083625524) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 9371756724247253647390) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 85221546852364) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 792710503989641228) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 1080980466318344259) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 123156845821996) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 747687700647411739) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 6493992585651732906004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 819744752580083736) (lf 8781587017975575740452) (lf 9597689991)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077577) (lf 138550679928886) (lf 15638077577) (lf 15638077577)) (node (lf 140203773452463) (lf 1130533262130511942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435924489) (lf 954870333990141982) (lf 891820483057057848) (lf 5435924489)) (node (lf 7583703085) (lf 7822338307344378200092) (lf 7583703085) (lf 7583703085)) (node (lf 7986667591) (lf 9298240000213807661152) (lf 7986667591) (lf 7986667591)) (node (lf 16980549813) (lf 7674593206973476683784) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985488019) (lf 12886237248) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7896125284738862252062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 1107970729880502284) (lf 8523604055) (lf 8523604055)) (node (lf 70926084087873) (lf 9076861010750892507148) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6510092319) (lf 1135039058432458864) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 7084369475098456277038) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 91269867438118) (lf 7449927751) (lf 7449927751)) (node (lf 3162439) (lf 1044916484390191124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006739467) (lf 1008913529116033048) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 130303739076749) (lf 86871887822876) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 138551351017536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856716849) (lf 1130538761970434152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 1108016358136594488) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 8855401011470265925660) (lf 7717953587) (lf 7717953587)) (node (lf 189122443132952) (lf 1130500272620437512) (lf 189122443132952) (lf 189122443132952)) (node (lf 16577650871) (lf 1044909887320424456) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910025) (lf 1144019869408149568) (lf 1677910025) (lf 1677910025)) (node (lf 516139) (lf 9298122870339612098590) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 936833944174329870) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 7305649321597894688782) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 8855139800492854706200) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575993) (lf 138550143057966) (lf 8657575993) (lf 8657575993)) (node (lf 16175145191) (lf 882802294390292528) (lf 16175145191) (lf 16175145191)) (node (lf 3473755) (lf 9076590800270807924758) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 8707610890496253411364) (lf 1335435)) (node (lf 3288653833) (lf 9371720692151699734552) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565911115702338) (lf 116560312827956) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 132507057873069) (lf 138002668585016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918820095354028164) (lf 13087506460) (lf 1062940780115361830) (lf 918820095354028164)) (node (lf 97318524477583) (lf 7527055294175667142684) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 8265096220299510841420) (lf 15101206733) (lf 15101206733)) (node (lf 132507057856721) (lf 6051171642093026263048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626117) (lf 1135014320159031342) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 7895990176750040891422) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 137997837139976) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658288700) (lf 6125057699778824273932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302683) (lf 16107044931) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 7822284272944942678060) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 792718756635082774) (lf 1925315) (lf 1925315)) (node (lf 3440943) (lf 891790796243009550) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 936838887815708708) (lf 13221601413)) (node (lf 10920940896786848202760) (lf 7896026202248525037592) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 15503777927) (lf 9298239976024551850036) (lf 15503777927) (lf 15503777927)) (node (lf 9298226494919463764140) (lf 1130531062973005892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739465) (lf 878300893987373086) (lf 8560181059691454447664) (lf 1006739465)) (node (lf 3288719405) (lf 9371756723147742019612) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 138552827412566) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517438318590189256710) (lf 918841538581725238) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 8855256897381701435422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 891797947766325260) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443547838) (lf 9076590794773249785868) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999886538786652302) (lf 1144030866671910996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 8265096202707324796972) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 792723704772952100) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 9002749779680795328532) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 8707908128071660404772) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 8855392002071987912728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557309087880) (lf 9298167919530025418806) (lf 127557309087880) (lf 127557309087880)) (node (lf 1144046262788374702) (lf 1044949473161969744) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 401417) (lf 1080953531370700830) (lf 107760730013752) (lf 401417)) (node (lf 7583834161) (lf 9298077833243826683932) (lf 7583834161) (lf 7583834161)) (node (lf 135804116066455) (lf 698134917183275016) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 747672313524437000) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 954868679756505152) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 9371864810638310735902) (lf 4362543159) (lf 4362543159)) (node (lf 17114603743) (lf 698139315632504846) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 6051198666989325418510) (lf 3318163) (lf 3318163))) (node (node (lf 6510092317) (lf 1144052854756982908) (lf 6510092317) (lf 6510092317)) (node (lf 12953575599) (lf 9371765740242601426990) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 936839992360697894) (lf 16040927463) (lf 16040927463)) (node (lf 3375437) (lf 8560181044298291658772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11476787339) (lf 1134996726496591896) (lf 792724802472640550) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 8855148809891132719132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 8855392024062220468288) (lf 130306155323589) (lf 130306155323589)) (node (lf 70926084186193) (lf 1130537662727225452) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46732801155093) (lf 954857684640227372) (lf 9002902928456405270596) (lf 46732801155093)) (node (lf 12282388627) (lf 9371954881531346681884) (lf 12282388627) (lf 12282388627)) (node (lf 761883) (lf 1130511267736879112) (lf 761883) (lf 761883)) (node (lf 16510779624) (lf 74775381082120) (lf 16510779624) (lf 16510779624))) (node (node (lf 204821) (lf 13690830915) (lf 204821) (lf 204821)) (node (lf 1548467) (lf 9371954882630858309662) (lf 1548467) (lf 1548467)) (node (lf 15101313232) (lf 1130533258372415502) (lf 15101313232) (lf 15101313232)) (node (lf 3522845) (lf 9002749776382260445198) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 6420178589958019465240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624304816) (lf 8855446057362144362542) (lf 106115624304816) (lf 106115624304816)) (node (lf 1908965) (lf 936845489918836784) (lf 1908965) (lf 1908965)) (node (lf 3178857) (lf 82471962476566) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 1044917585512824854) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 86871619387416) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 7527136372163099492404) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1130533260654116912) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 878288799225069596) (lf 1062940778772758566) (lf 5167620109)) (node (lf 61026184060967) (lf 6715389547731715719196) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 9371954901322555981888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 1130538762373087342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86321931657363) (lf 1144008871808360492) (lf 9003056051943247773766) (lf 86321931657363)) (node (lf 31339638579221) (lf 7527046288075924013086) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 1044920334828765192) (lf 1810643) (lf 1810643)) (node (lf 1999080) (lf 9076861008551869251592) (lf 1999080) (lf 1999080))) (node (node (lf 3825410057) (lf 1080976073842098252) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 8855220876281263800364) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 792714901499109396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 7305658328797149446158) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7231916400593078714404) (lf 1089541)) (node (lf 3825606693) (lf 9297942723055982067736) (lf 3825606693) (lf 3825606693)) (node (lf 14295801989) (lf 139650057355316) (lf 14295801989) (lf 14295801989)) (node (lf 132507057823917) (lf 130852286480440) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 1080953531236483100) (lf 936845484885475376) (lf 1171471)) (node (lf 131403384971407) (lf 8855220867485170778140) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 8855446073854818779212) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 8707502788712033533960) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7822122132367603810436) (lf 12080930868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098977826827436180) (lf 7084360459103108497438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 8781388846397831544844) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663780156267462668) (lf 17046986878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 112161729380396) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1130517865746268182) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8707908115977032499214) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 734172511369134104) (lf 1107975676205924388) (lf 1543577607)) (node (lf 11745452171) (lf 112160387203096) (lf 11745452171) (lf 11745452171)) (node (lf 13356277897) (lf 112162400469046) (lf 13356277897) (lf 13356277897)) (node (lf 13503521126143666995246) (lf 1130538759554515012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3288457225) (lf 918823944785068062) (lf 8707908134668730171440) (lf 3288457225)) (node (lf 62126769446959) (lf 8264961085922410414108) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470204565) (lf 138554572243056) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 1080963977066709046) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 7822284265248361283614) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980353229) (lf 1130531059214909452) (lf 16980353229) (lf 16980353229)) (node (lf 70927023841345) (lf 1062926485121597452) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 253981) (lf 1144031966183538774) (lf 253981) (lf 253981)) (node (lf 4362592311) (lf 8855446056262632734764) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1044925283906158628) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 792714902036152340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 9076861023945032040484) (lf 13356032135)) (node (lf 97318390292621) (lf 9371954879332323426328) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 70926084202605) (lf 1130537660848177232) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1204243) (lf 1144001175226966046) (lf 1071971067906097208) (lf 1204243)) (node (lf 105564995961004) (lf 138548935098396) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553853078) (lf 1130484879457419272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 8560081958509419560968) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 1008911880586788928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710617616408) (lf 138549069316126) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1144037465621446814) (lf 792718756098211854) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408145) (lf 6493929531958414721038) (lf 3408145) (lf 3408145))) (node (node (lf 1351843) (lf 6641530511643681980440) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 112161863598126) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 1130533259983028262) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 9076861015148939018260) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1107967980296126486) (lf 1335429)) (node (lf 1035927981061849222) (lf 8855148807692109463576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 1130537658700693552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093899) (lf 878297595318222876) (lf 8560181054193896308774) (lf 112710479093899)) (node (lf 91276186993368266130636814) (lf 7822194192156302082076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225898279994892218925104) (lf 5534653800828964536328) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108525670547) (lf 11678277678) (lf 1071971069114302544) (lf 117108525670547)) (node (lf 64325255864357) (lf 8855211861385427648542) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 1071941932593037320) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 8707502790911056789516) (lf 2089211) (lf 2089211))) (node (node (lf 10268885140) (lf 1144026468625399884) (lf 10268885140) (lf 10268885140)) (node (lf 1466523) (lf 9297969755648862617644) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 1130512368053829652) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 747675612059320334) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8707655926492527198244) (lf 4630814725)) (node (lf 7046897701) (lf 7822230218754297856024) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 139104127590605) (lf 138005219033144) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911367) (lf 1144003926019784732) (lf 1107982273275691056) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 9372081008709192351820) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 666607515399782408) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957885309060) (lf 963877534721294388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 1130494775330652172) (lf 8389369941) (lf 8389369941)) (node (lf 70927023792239) (lf 6494001588452941152268) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 990895282651873428) (lf 963886874261880899) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 8855355984270085161004) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 1130534358420930582) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 1071934785230585870) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 878288798956634136) (lf 7674737337554715590692) (lf 2617434119)) (node (lf 24741897609229) (lf 8855355973274968883224) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638077637) (lf 117659958689846) (lf 15638077637) (lf 15638077637)) (node (lf 132507192058031) (lf 1130517868967493702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219407) (lf 10603749406) (lf 1062946277673500720) (lf 5436219407)) (node (lf 7583703085) (lf 7822284264148849655836) (lf 7583703085) (lf 7583703085)) (node (lf 1098995421161226388) (lf 9371909876321398472788) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662517) (lf 6494001586253917896712) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834823) (lf 918839888039215168) (lf 100615582834823) (lf 100615582834823)) (node (lf 1107989974220161174) (lf 9371810767442782191646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 1130534357749841932) (lf 6510338135) (lf 6510338135)) (node (lf 70926889525345) (lf 8707754992490189996044) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6509813785) (lf 1135030264486920288) (lf 6509813785) (lf 6509813785)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 90170356400164) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 8707655917696434176020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10268778629) (lf 954846689523949592) (lf 7231916401692590342182) (lf 10268778629)) (node (lf 130304007577765) (lf 6641539521041959993372) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 117660629778496) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 1130533264412213352) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 810742495423397932) (lf 1071986461069115448) (lf 14161191059)) (node (lf 131954281685164) (lf 8855392004271011168284) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510256153) (lf 747682759421771784) (lf 6510256153) (lf 6510256153)) (node (lf 17114783927) (lf 792708309798223880) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301653) (lf 1080971125838446656) (lf 31337759301653) (lf 31337759301653)) (node (lf 499739) (lf 8855392005370522796062) (lf 499739) (lf 499739)) (node (lf 794705) (lf 1130511268139532302) (lf 794705) (lf 794705)) (node (lf 3277079) (lf 6493992582353198022670) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 9371810785588483047582) (lf 117659421818926) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15503777959) (lf 137999850405926) (lf 15503777959) (lf 15503777959)) (node (lf 3293529) (lf 7305658333195195957270) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 7305658340891777351716) (lf 1335431)) (node (lf 2617548809) (lf 94568200896536) (lf 2617548809) (lf 2617548809)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 110016382146554406048989228) (lf 138001863180344) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 918841536836894748) (lf 1044926381605847078) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 9297933718055750565916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223437) (lf 138552156323916) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 7674476113383164837896) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190661) (lf 1080959579020197934) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 7527055295275178770462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 1107970729612066824) (lf 1728715) (lf 1728715)) (node (lf 70926889558125) (lf 8707529812508821061644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 237595) (lf 15033172035) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 9297978762848117375020) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 1130533258775068692) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 8560081961807954444302) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 792723702961012772) (lf 13221568645)) (node (lf 7046832137) (lf 7527091320773662916632) (lf 7046832137) (lf 7046832137)) (node (lf 12027736550504384708614) (lf 9371909858729212428340) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167084) (lf 936856485035114564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95668115988618) (lf 783715955963707422) (lf 8560172052492199690288) (lf 95668115988618)) (node (lf 1450033) (lf 7896017197248293535772) (lf 1450033) (lf 1450033)) (node (lf 7852433477) (lf 139652204838996) (lf 7852433477) (lf 7852433477)) (node (lf 16443662515) (lf 675614714654539784) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 1144013272338382900) (lf 47832447000599) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 7527091324072197799966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 137998104985612) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 7674638245168773726220) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080563215) (lf 1080980471888609364) (lf 2080563215) (lf 2080563215)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 738671706507608084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 819738699561877528) (lf 9002947946860493013028) (lf 10134560903)) (node (lf 59926672416781) (lf 131951596797976) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557309087940) (lf 139650191573046) (lf 127557309087940) (lf 127557309087940)) (node (lf 1144046262788374758) (lf 1130534361642156102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 401421) (lf 963857187447791646) (lf 936856480001851448) (lf 401421)) (node (lf 532529) (lf 7896125283639350624284) (lf 532529) (lf 532529)) (node (lf 5839052823) (lf 9372026976508780085344) (lf 5839052823) (lf 5839052823)) (node (lf 16443547861) (lf 8560036922513145774088) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532435) (lf 12885450816) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 8265060166213724373022) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 1130538755796418572) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 1062926486464200716) (lf 3162371) (lf 3162371))) (node (node (lf 237593) (lf 1135039060579942512) (lf 237593) (lf 237593)) (node (lf 8523341871) (lf 100067235512366) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 137999849816102) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 1062930883168108564) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 1080953530968047640) (lf 8707655927592038826022) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 7822131141761518780444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 139650862661696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 70926084186217) (lf 138004279591016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 918841537910636588) (lf 130850474541112) (lf 1220629)) (node (lf 12282405043) (lf 9371909845535072895004) (lf 12282405043) (lf 12282405043)) (node (lf 189122443116568) (lf 85221278416904) (lf 189122443116568) (lf 189122443116568)) (node (lf 135805995245751) (lf 1062924286098341896) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825410071) (lf 1144019866924638272) (lf 3825410071) (lf 3825410071)) (node (lf 417835) (lf 9371909846634584522782) (lf 417835) (lf 417835)) (node (lf 123709958095056) (lf 1044920335231418382) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440925) (lf 7674584203072756809742) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565637) (lf 9297861658262689251352) (lf 125905692565637) (lf 125905692565637)) (node (lf 8657575985) (lf 139649654702126) (lf 8657575985) (lf 8657575985)) (node (lf 16175145191) (lf 1130511270421233712) (lf 16175145191) (lf 16175145191)) (node (lf 3318163) (lf 891795194289520662) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 8781397866791225835556) (lf 1597579)) (node (lf 7046832167) (lf 7527055291976643887128) (lf 7046832167) (lf 7046832167)) (node (lf 11953868503918561476612) (lf 117659824472116) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139104127639757) (lf 127553751547960) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 954870333855924252) (lf 9076870032243798425638) (lf 918828891447050372)) (node (lf 131403519221927) (lf 95667980976156) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 8855392030659290234956) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856689) (lf 6124958618387998687240) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108525670533) (lf 1144009973803499566) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 698136016963354636) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672121417788) (lf 6493992581253686394892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1130500273559961622) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 1044913185855307790) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 1044925280483213348) (lf 11074183301)) (node (lf 3154485291) (lf 8264961083723387158552) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 7527136373262611120182) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007367613317292) (lf 1062957274601717828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122893) (lf 819744752982736926) (lf 8560226095687728234544) (lf 122893)) (node (lf 62125695688749) (lf 7084369465202851627036) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 139652339056726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 6493992579054663139336) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 9297978755151535980574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 1148555359906676926) (lf 792710508821479436) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581552459926) (lf 1080981565829988419) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091053) (lf 8855392013067104190508) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 90163711868955) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 6494001592850987663380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 918823944382414872) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 9371900836136794882072) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557309071496) (lf 9371954895824997842998) (lf 127557309071496) (lf 127557309071496)) (node (lf 1144046262788341934) (lf 1130531063778312272) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 663561) (lf 1080971123556745246) (lf 1044943972181000248) (lf 663561)) (node (lf 106114751783085) (lf 116558702215196) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951430) (lf 1130480481410842632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 792708304966385672) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 954870336271843392) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655833) (lf 116558836432926) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 1130485979371716622) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 6493920524759159963662) (lf 3482023) (lf 3482023))) (node (node (lf 532505) (lf 1144052856904466556) (lf 532505) (lf 532505)) (node (lf 12953575583) (lf 105564793733166) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 1130517866820010022) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 8707754996888236507156) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13624270987) (lf 1143997876691820568) (lf 882796790993584166) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9297870667660967264284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 8265105220901695832128) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926084186161) (lf 1108015261108060268) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46732801187861) (lf 963864884029186092) (lf 891820486949388356) (lf 46732801187861)) (node (lf 16308953267) (lf 9298239962830412316700) (lf 16308953267) (lf 16308953267)) (node (lf 778315) (lf 891797947497889800) (lf 778315) (lf 778315)) (node (lf 16510779624) (lf 936823497874341896) (lf 16510779624) (lf 16510779624))) (node (node (lf 1677893641) (lf 13691805772) (lf 1677893641) (lf 1677893641)) (node (lf 1548459) (lf 9298239963929923944478) (lf 1548459) (lf 1548459)) (node (lf 15101296848) (lf 1071941932995690510) (lf 15101296848) (lf 15101296848)) (node (lf 3359007) (lf 9076536752677232869390) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 6641539518842936737816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953567420) (lf 9298167915131978907694) (lf 12953567420) (lf 12953567420)) (node (lf 1974505) (lf 1130517867491098672) (lf 1974505) (lf 1974505)) (node (lf 3211625) (lf 882787998927192086) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p27671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dda92ad01924a7178c928c1e9041d493e20485d709aa10da926c29f2345492e1f68565037d09c613882670731139e20385b3096e108a272c4e50a1e139a924c4a909c50d4e25c842286530d4c194813e827b102421b813d06530ca43ec43538bae136c21b435186a20e141a952478062481a922c04b036e04f203ac04b00ea001a0b0c00d00120582921c00902c50ca6407876e864f0ca41be8326a48314e491fc55b0aed45ee033917aa47b05342b184e2a47704542a284cca473142c28283e70e7905a601880710026027a0b2c169002a05928d2c6ef234948de0f3803b03f128d61b1835906c228d291ac0eb024948ce251857ca27714e42bb463f8036023c89d463b8c7e162c31d52318e1214cc04491b50c2a0984917c8330f2b20643ca522d847e0a528fec1e123f948ae2e3820090b301dc04d484ba45621640e8884aa45707340ef88c0a4530734913c1df16894896520922383a2281a910c3e30695487e0758162a43b074c4fe521ba42648660f0921783a6281a909d21314a9485624d84991925484e0e68b62a423022456c520f81d604aa906c1df14a9482e03b80b4a41301dc058520780ee027a902d201240747f452a520183ca47fe0f08a40a3fb077c63851fb8a260e628fcca1b039a2c32079c19d01e614820e0c19d0a0a07028f3c10f23cd47de8fb8a6303a6283a8fbc1cd03c22de2108c5ed042146c68d881d713ea071c507447b87ba11ea8fac1d913dd47ce05a824300ee09fa8f8c40f0a7214ec21651e983c221622bfccd923d115f62bf85050af91ef61bc87c90f7947be19d91ed907e1ebe41287aea3d7103c2e1842d0a8a131c88c51e9a3d227cc0e38a0ca3d307340eb8a7aa3cf151488c4a03a3ce47a40f281d3140547a68f38a0d03a229128f3c1cd03c2077c5a441c1816a07020d8c19b036147961ee86588e531ca40f281e103b627aa8f1c55f0aed47868f081df03a207644f051e1a3c227ac0e38a02a3c307340eb8a70a3bf01dc04e51dd8342066c04e51db89561af28ecc7d7103720a440d51d780ee02ca8eac1eb048600928e9c3dd07f5474600b85a4a39f176c21ac409086947360f485e90b4920c641887e7904a1f9a35cc5a50e221ae429051cb95f2071c5bc4757904e1d5a8e4c3c907f1108620384208863102421851c7904e1f528e2c50d0a3e122238dc7090e353cde06880df01ba3cda38cc7090e31470e38483a70e351ad638886b4a383101c2d684208d6b1ad429051bf81d6049a8dec1bf07da0fa432e40a58aca0fb439f40a18142002c052465f87ca197a8ddc541084a12228dcc5ff093e1ab28dbc3e10e1e1b9439e51b58756185438f41bf833a06fa27dc55d236511ee12082df056111d623a84fb08f544a6299860f225146ce38783e10e7d46c64fa81cd14f933660f08cd783b6074c4f04c8799ae321c64187431909335e66c8cd70e8e335266cc74b0ea233628d7ca6314ca1d4452247298e5227cc0ec8a448e53075c0ef8ad0880b151c394412f8e1a1c9c39486b30b7a1692094c129001a04ba201c40506f6100a26ec06509b946b638786e50e7a143c35e515b85be456a26ec41109ba17ac22051ab87d61d028d4c1e90419469e0f485ef041946961f3873a898b1a6c32e44c18982131429051a383d2178c106481d8db61c0a3f6c2f706991d663ac87ed09e51d0638787408f67203c3d9410383d20822002c40f03ce010c0124001800a0004081476990521da2406c82710191d763ae881c9aff36046bf8520a2df1fdc3e94103820645bc27951a18ad213d2040c1a10101467e04380891529467640787eca337170431c51998c06195a8cbc70f042217a42f68740a32b17b4107519383d208428c8c49d0aed1dee29f877aa31f0ef40d7518d823e043c012518b8216046401241af8a8a06ba8c4c5410995461e2f59185882211028c1c4110bde11028bbc19b22ed46060f485ef042145d61d883fe903f066c8ba476b901e1daa404c81f101145be8b78768a2ff1c34394517d90521f328bdc5ef041d45e6404881f0f9d1e464178790a2d3066c8b451778a9245d61d981b0a2e713cc8b8c7cd22df20a43f5511b8a92446a8b4c54b22d11cee387873aa2db1f3441487fea2d706740d080b2a2d30f040d851678c0618da40bc8170d1545963d388251061458e12082aca2c316542cd8656a2bf16242c5865690731d8441a4817907220ec409475f8ebe205a8a4c3a922914576890882aa2b70ec41fd5159871a0ad28abc095036145560f581ed0731454e120827ca26f1c2489b5139878e44e23bac82f0ee945468a183f8a29f02bc0e040f381e606fa3d2c82f0f49453620984150a41449e893868ea297184413051498a6e184438f514785ee451612083b70731450e41687c2a2830ee489fc113223144f61db82ed04f944ee0d881ad077204aa89cc2f1067544de29b871c8cbf06740a581be8cbb19742c9865e816f02dc00980b88f8f21141fc87638ec61f1a89ac14f032544ce420879f90321e7a898c29510261e6641d8798a25f03ac012512d833a0702895c4a9099944a6345871f224f2054416c82f1059449602a80b28eff20ec3bf512390861e1e3fc8786a24320ec41c511f875e0fea88ec3b704f1446e0cd80990ef70ef40d847618ec21dea0d7c19b022a06ba88cc19b035d445e30583930a41) (q (ReplayFast.packedGroup 6 0x452238ec7090e391c7e384871e8e6b1c2c39a477d8f921df23f1c7f90fc5001e3fb80068fdf1fdc3f747db8fee1f6a3f0c8190fc11e3640c878c8f4f20943d3478b904a1e2a3adc82f0eb51f7e41787de8f7320ec3dc47ab90761eaa3ddc80f1041161e3fd85868a071fd428147b98fe6140a1bcc7b906f11ede3dd83788eb71edc1bc40078eb6001a7bbc59b0c6d3c960cd92869d8b0134939487f83ce48aa43dc71123b521ae02991ce880b1c34202482987ba456a3bdc19b0ef503d60cf80f48d7b1c4435e424b83d6092a39cc70f0e711cf6387873c8e7f1c3c39f420b83d2082a0d5c19b035506b60cd81ac8367066c0d9420183ce08020ffc1e703fd07ee0f381fa83fb079c0fe442d881e10b2305c7130c151c9e38687268e4b1c3439247238e1a1c8a180c1ed060112ce20a84b283f3079c0fc41bd833a06f20e1c19d038506ee0ce81ba8e571c3439547cd875a44da3b7c0632329134602f927a814b1c3c052435380ce4602104c04d00a63db2025c3531d8a012c02b820909a217c43b7420d804a165c106476f80e200dc22b420f8952137a104c353209e083c0299019009a3ddc762804b00ae134481e823520560a7405cc1e90172052c1044765828600923abc6630cad0d4e1a9816d1d8a012c02b928b00e10d4e76283530096161602b80330883062403843539d8a415480c85ef09a2111c82684110096015c7dd84b9104e1f3441487eb088101d602b807080973fac03a8051209e3b14938804b1eee17bc92b828180b207a414e820c84f709ec1bf828085371bd4381414180b64612055c6650be501d6268903d253a01d492b81e9041e17bc762805b041a0a747bb829b050645ec1958feb207a05dc208806f06a641641a784d905fa009403981b702821dbc407876501550d4e0f4820f0bde3b1402d914722f501d6762820f00ea111c8264075a4ae07a410785ef1d8a016c106829d1eee45ec81e807109a216b4203832b1fd605dc7628027006601d47dd8585250612e41a9929309b221ac3e6905720b21b4c41486ef10f61fac82d887f0e8a13da03ac4071d8a1344013803300623eec79280e906a601d43ab87caa4af134481e82352055451e2089268888311042794827805a0d4a3eac6030c69083e10792890faa3fac762803300ae083c0b680708fab05cc107432987c6451a107c4d1207a4a7481e820f253640aa107cec500b207a4268904f0b9e102419492a103123fac26b84370fb2203c3b787d50bda083c106832b053a495c0a047d59d8a13448278329254206247f584d70b9e102421b87d5104e1fa427a87d9101e1dbc81e90590662074c0a052a1a0aa4064762805925220ca294fc167003602d2194c32924e3406482ac4d1044640f2194d04f09a240f47dd85cf08123b140f4805924e23fac07484d7065210dc82c87d90bda4152938cec500b2413c8ca9270a53b088c80c525d8bca180c2d25055901e1dbc92e9054a53708d4268529980e2002c05a519583d20d248ca432988120ca2762c4d11d8a08e481e47718ee204fa31fc5490c7d0d4e20385ad06a549de2049276a51f019c8c14423880e108a940c5cf0869084603181e90692084293bc4d7086d49d603d8520a4ab01848c2505581d205c409f50538a821332403c829100d31fe2d984bd0d8d30ae12b85b108de49f23f8c55d0af51ed641d87b506f1134626887f100ce406402d8ec5044240f23f8c7f109a1208e1f084008fe3413c2048045207a1fc402b805900aa3fac80c8f77065a176c0bb84d7086e1f64407876f036e05023f8d03d1d8a4a04762805f24e91efe2db86030d2218e2219c4090865136e2cd865a8653136c198832889a3414c93b8ec5089a13422ebc4070302208a268d2771d8a414c827903d0fe21efc7f5807108a600cc8268fbb0302175c26890188f7f0144038925508a600cc8268fbb02ee135c3df47f1a07a413c0b68453209a31fc0c48fbb0972175c80c87f120b21bec82d857d20ae0c9c2678571062230aa2ebc40903d2178c107832b069241642eb84d5104531fe827816d1fd6014426b85f9251e175482a8c7f0bb6406263fd05b0ae215f48278feb09ae40f40f4820f251a4934201902b07e631fa947c409251d4956195832d24a94a5e0f4917aa52b1bd41a844d1a09a40f47dd84b9252a416437d9057064e0c4451784cf899e141c26852958bb6102426a832f104712e401684f30fd61fbc41487f70f9a208c21185810dc54a4e0138037006641347dd85b3062212f4211875d0d8d1fc602984d50fe2493a948c03300e14a3e21b87f18faa209c3f484f50ae2416a3dfc0e9097204fc27987718ee21efc3f8528d8dea1392945c033251305f47dd52878a8a06b2942c58b0cb54a0e01684b901d2108c09f87cb0edb209c3b65277a4ee414a938d05b24e24162940c221203149c692784d50faa209c3f49270a4ef40f41108233203249dc815527f8f9a12e441487eb09ed49f63008616a4f70a748d152798b2e16640125277a3460a7493ac0c51eed49ce2ea8434a4e315c427a526f82a6064a936c65724d71b942d247d38092493a220c4d308811b0e01484b709ce1b0c3aec75d0fa549a637a8440a4cf1f6c32387f7102149963018638a4c70a1c32352618c06196a92fc6910bba196a92ec32b041d496e1248398a4b300a42735257836e) (ReplayFast.packedGroup 6 0x4b9e416871ca5cb0cdc0db828ea5c70f841ff52e187c245d296fd1690a9609cc8bf52dd82260c92964c49925914b6e25484e08673080c19c52d985ca100a96bc53d25694b5608d8324a5a7017c01252d18c86205a957c58d255d4b3e24c8c2aa59b1e7c3d852cb8c5645fa964c60f102f205c39a44778fbe11da963c3db07f54b162af865ea2cb459418c52c38242446257fc61515fd4b0630a8bb6a57f1b5439352bd8da61c9a95dc53f22f54ae63708732a56f0bc43da52b58ab615e2959c3a30a5a022c958c0ff034d20d629c85788fc71f8c41a52af8b3618d2956c3db223d4aae01f81f8a5530f640dc873302621b7c1a752a78c2a3d5a952c5bb03f54a8e29f881ea54314fc0d8529d87b60ffa94dc4b909ee467401687d1220549ee0c4921ea4ef060425c802d22e6108a938c5bb006a07f20d4c039025a066c0d48520a25f0174897523181de00928e0c0ed06010aa602f82a8a32b0a543cf87b6a2db157439e44bd897a46527b2c05f1ec944463da878f04c1136e2ca84daa1e300ec0fe50cd8b8a07ea84dc5632259419e00481fe9fd71adc1804fe78b8e010c7f3431f807e171418f81fe9f57171c021842c849718241254f55853a0ba2783d16d08413a0617b834e805f00bc7838e811f563d5401d92309f5700bc0688f069d0347047aa802f1e0e02f47d58e81222208e48784e81805e3c1c74090cd09a2426c11090f09d0300bc7838e811cfe0874114909b20ce017c7f551c1805e3c1c8e09231a0ce085c84d8229219a08c488884d11f5600bc0628f06a38343c40178f07046608e4866911104da44228c1c5c503fd444e28284e2a217051c07a51098b7607f209ec50f0aed00be09e802ea20712e421150098db6133a09ec057027a43347408e7f2012419c01a90f1046a086c8c15009844e43c2017c02f24e23d54018813d219a40248889103043e426a881c059246140267d58455238100be09e90cd005e426c10d90f0805f04f4866802f2212112c071910a805f01547b2911324e23d540188077201204f47408e7f00a2135c2ea84370fae45f493b911108a63fac2f1910320ce46a42da802f08420a94233809f23be0ef413c5277827a433411a90f0a4e304f406b90cca46304f48668e811cfe43c411382350436419c8c1d11121363fae2f185bb1fcf49448d481ff065207f220fc5c703fd04f67f58fab083e426c89491132306442476287d722fa04f47f3923108aa11448888827220548c67f58fab2383033488544918b8e07f220fc13d1fce12448888453220600b425c8455089a442c884886b0fae45f4211841f0b4e16d423590671eaa00d48d0c26d03f9464e37184d70eb31d643ec514b806a07e2220c05900e104f6019813d2012015c220413da296442c09e8455222104f68c1910909ae452c8858feb1f5606dc0b985cf0dc604f43eb87d90fb6000c8be919d100a114488185ad0842119c8c991a10949464e33185f2a307452c225910aa2973fac0668faa81730a7405c4feba1e201547408e7f1fd6419c01a914b2222088c84d8281053a162408181fd03fe0bdc135826507320f9405b514b806a11542dd910b03fa09b406c8f548ed71dac3e84feb845e085488884d121351dae3b581a502093dfe08983b90a9244627bdc2a30169124611190f08917122c28484909eeb18b435442a9855217a48c94f6585523faa104c20900b2452c7b291831ee93d968a58209009647047bd85d51efe3d9426b927b0dc53dfe3b78f711efe13549189271086147068948fba8f7716b482a90568dc7014493b46058d961692273c6b109ce1b8c3dd87d084d309a430291c0a5271e543db528b8d0e19bc818528985ee0c82943c5ed23514a0e12485a4a4ff1ffc2f952738db61b6421644c7898e10b2918c1850ade135427a51c180f2092a82ad16d0be53df61ef84009ee71b6c2644f0d88d24702104d231089a452c7b68f750412176c2268f7500963c347b284d724e63d7693884369e1b012c2b784531ee611347ba80571efa2064786802b08d63d740c28f709ebb015c6b0927f096a12e47ae803320aa03ac093887310ea293431f8024a4ff13dc8b8841e9efb05b40c48f5d005a12e427b87eb0fd245f48e384e7249e3df437d8f7ea4f749c4939c56f02e613d2938d19d0fb1455e92784d522ad49a629e8722a4af16a433c85f2a46348c402580cd1ed948c68a58f7904463dc2915d27f104d476e2f39184a39f14e429051b587da465e2b2912ca0af00ac82b51958b66108a8c0c4d9206945ee1d99118a2b70f7c0dd51578fb2467427a514f85fa03d28a5c0cd009540ae815903f2026087c81251498a9206b289cc4cb0a2e122289bc5110aed44a602c9018a22f157c0de505f8aca070a82dc46301014166343867520bd415e23591c08d671c1c3598704a0ab03ac90f8167209f0f94826c55f225940f629f81aca05740ac816821b203540ae11182352021406614f8feb8bd246a27ddc0cd01c63dba05cc05d017104f6028813c98571c24894483b875648c2417c1e9232d2096389911690430eac8a54819806201c2407c05500e11fee3358c2a8ff31c248da47f78a92455a390c7090e41069e0cb81a6883b101c20e441f880e107a3fac357227106e60cc81b8886f102421b47f387d2453a398c70b0e611cde38587368e671c2c39947c98e12))) (q (q (ReplayFast.packedGroup 6 0x23d2476c1e91ba2079c6de82151be11b0e0cf81a124f1105e698841719e645ac05e8d668cff16cc3614417882e37d401a80331b120e041c982771a62066c286851b0972132c22a8dfd238a11ac6a888ec882f34c401b8cf3089e03546fe425584aa19fc20b8df5006e33cc0218dbd045a37c220bc67f1a62381412a851f0336143428d841708de123c48482591b7a00fc6c484cb097235460428ad49213143428f8417091e19fc6988e0508de09541c0839304fa23b447ac0d119e523b60cd8a8b006606946c4467f8cfe3524060916b1af519fe12a8381072609f428f850d11da23d448480370066123c33f888b1aa211541158e3a8cff095c237867f018245ac6ae4d5181b638da484c25511da0e041c9827d11ea45ac47dc0c119c119fe0cd867e91eb147c2868cdd006e00d4019848f2732349c1158d4508aa4e7c6918d390a1a146c26584b9175123b606982331a69202e405916f084123ae05982b09117222c021803719d5222e67d80351b8919fe0d28a8a84ab0e041c9827d273619fc1c0839304fa067c28a83890a1a06847048255273223d447582ad03d2009447d888b1a9a23b46a28d590e7e45fc48489050e5e1c5c6aa86fb1aa1222e0cd8087111523ee9cc819b1116021c6a448eba73223ac0d0819d0176067c0d093a103d223ea9ccd3a32732352212ace090cfe0e041c9827d0a3e067c1c4850d0342123c207802503d20ab47f393a111d64e8c12a8d48a747094c12b8dc8a7434e8414482851bd14e8628f85150a1a146c6b182871afd3f9e0d0819d0175382633f8381072609f428f819f071214340d0819d1c0a34c47048dbd27460964247840f004a07a41568dd111d60a3405d8d668cff0e041c9827d0a3e067c28681a10cfe381469893a11b7a09649d18fe7091d4e8e6de8259033e068447a846d08de37f46fa840f004a07a46e88451042e33ca9d0c381072609f49cd42559a5a347c693828504aa23aa9cdc19f03424e8233fc67f07020e4c13e819f03424e6c12a82571a4e4e860fe81e70b1e00929cdc381072609f49cd48f5833e068447a88f700494e7e9cf846d08d234e29cfcd4108de38da9cdc19f034223e447dc8fb00493f9e20788f90049392e725822b043e36da725cdc70426378233fc381072609f40cf81a11a9219fc01281e71b92094c47c467f87020e4c13e867f1bca3f9c1098dc88cff147c0cf850d034207a4012840f0b1e123c33f8d491c9607f46e44e4b881e38fc12988f708d639841158e6d04521154685467f8a1a147c207848f2736095447b8e4b0cfe4e761158d448cff143428f840f091e095447b8e4b1a7211a46a08697120619fc6ac4e4b84aa103c237846d1c6e08ac71d8697120619fc725539b8b1e103c9cd825711ee11bc0fe8dc491db0e041c9827d1a62067c0d088ed03d20094115858f273707f469348ed9a62087c69648eb833e068447688eb00494e6612a8d269fcf163c0fe475989aa1d649274a718bde019c7f3462583ca29c230dc61b0c4a16929cbc415082213829bfc3c10a964dfc8bf86cb27194e560f581e905554e4e2a2807f00ee14841c181b0a013048c8045391a2d200e49b3415b82ae056c012538f848e0ac29c6c6230c3216920aec3e50ac605740df538b87ca052c0dd53898ac605340de53878ac605340df42638a2e1444271425f84c60db412f4a7183b6074c53853858a8a1b4c9bf53678a964d9a9c1c113064d4e062a5937f87821c9a9bec59b0db94c5e2a59316a6f7171410053698a964da2159c6ed0ac21cf2157c2b3070e0aba792c1151e494d161dc9344a6f319449b65377822a132a9bac76306c20fe29b9c22120f94dc60a88192a6df15749b6c3eb0e7d4dae29f9140a6d3044c9b347f18a7a1fc29b3c3c122314d961e09169090610123d5c3e126651e8e3d587a2a6c714f48bf53618bda082a41dc23f057a20ea9afc6c106314d761ee82e8a6b70ed49715359876a4a729abc3dd26ab0ed41ff5353876a45fa9a8c2b708054cbe1d9932ea24715641ec86e122454d3e29f92f4a69b017c081534b87b2156439a53498f4e0c5a9a3c64118554d1608981aaa687183c9a0c495102d4cfe2e081fca67b1be4382533b86b23e82959c3a925661b043be883726314ce6299871ea66f08fc88853358d764702999c3af07fd448e09d8737224606e2998c7b50f1e0972997c3dd07fd4cb60318102a65717040fd52e58dde1cf23dbc20307a206641bc87b70f5e1e7c97253298f5e0de2993c203051d4c961d9929ca64714e495a532181ee06aa98fc3b307fd4c3e30883ab0f920214987531d87ba0b8c200531b847e0afc13053198c2a14cc3905317878245fa3fcc5330ff14c561e081aea4cb0e7c93287c307f20dd41b9931384c20c64988c7a70f2549963c887a524c94c3e9178262a61b1b048b2530b8ca24692932c26106ee0c62313c5bd24c91876313861d0b4920561b091c889ff0e9c360871c88ef205c34584ff08ee2052984c3b125be100a983c6431855208e1728822a5df0efc977530586c20b641fc53038c861cd2980c2f706494bfe8a8871ca5fb0fe48a1871ea5f71f8c23852f9a3da1cca97bc11b09994bce29f92f2a5eb15742bc52f38ef6446401c808d020e00928b2c3a722ca1c72978c7af0f054bbe29e92caa5db17a410552eb895a03d2974c21720e9) (ReplayFast.packedGroup 6 0x39b42dd8381071e37143618e610892394c22a8d0b1ab238fc73d92590f96471c3e98e7f0fa2467425b851b0a1a13244768e2302da08842798de509ae35d2475c1e71ab238fc3618e61033e1454286851b034234c4685844b1ca635ec73d84c9096e3744476806d031200946d5939711d537463618e611a62342c6bd8d591c7e112c72985cf0b5a079c0cf8381071e06846ca802d22061f2c8e386e31b56015c012858f1b8b0c940ff4d7b8d8639846988d0b0896394c6ac8e3f0b5a388c18f8d9524ee088c26a84d71bca39fc6bac76f1b5534c62f88d751ca6104469e8d309aeb356403485f1085e116a6acc6c31cc21144685844f1cda08e47114d41856a0ba2361c6c3019a35ea69ec19f034207a403380249a7300c404e4d1f9b9208b471146c38d8637248b580551a16017c69c46c39a3e3524249851f033e14340d0803b0d86001469e46c39a3e35243618d7b1a82033c7024d418076066c0d08d408d87347c6a4803b033606843618e051a8309b404d46c380aa342c361821d1bc934f624391dc8d87347c6a484930d8601646858d3d04da38141198e229a7b00ec28f819b0a1a06840518491090d1b0e0d0819f03ce347c6a4803b004a147c249819d11a2066c44e850d000a121c051826d0b1e1b0c0ff925103924ab44ac4d1f9a3e03546854d2d853a34b269cc2171bc9347e0618d1f1af534c66f282251cd934b60d0819d00be02ea68fc05522d5338629b83ad0e3d1f16466895503aa2652348c067234d105e3ca87c4850b0a1420b80bd0186340a20bccdd01923502142cce11a3e03546ba42558c060e241c785b7239a1ba41a74253818e094c69880d1017e33cc02a8d6684a7037406b80cb19ba015468f40c784a6105c14280c70d2200d412a84170456349c06b84168d23094c20b819f033606840ce80250b1e0b5c3488895038e2312475c4d713611a4636183810712447c96381ff24a2392a142c1e703d2392a12ac2531a8a105c8b580c11aed094e1298455018d094e12a828504a617a44758d2d1cba1a449284d2d91d6105c11a8e1a990303346b048eb882e036c47546918bd2180c28a83890d223562475c417050a094c7b280cf1a3d094e1298d41082e06840ce80c1016635d2129c0c7050a07a412a819f0342094c2e0803503fe1b0c0129251255a0b660cd819d113a23440e4895884a7105c063828511d6094c0f482d907260e0413b851f0a1a12245d38d2d08d63202696ce3b04563712129c24d01c2094c06d8c81a73a349a475c28507260e240d0819d0bc623ac8d442539a82094c0254bf98dea137a47dc60324bd0b660cf81a1081e00dc0124285850a105c47d82d901b6105a47dcd2d0426349a142c2d9018e105c1c9819f071206840f38035004a45ac15580db1a5a347c142891285b3377420b821b1c35038601a939a818f105c06382d901c2340a16cc2d9082e036c66e485d8d961c9a3ecc6cb0d79139e0c38dc085b3031c0708416818f21743ec82d9082e09541c983810d3a23ec13b80c719ba2fe42248cff1a1e17540d0819f000a33ec015839307020e240608ce11fce0ab4928832b09ce345c3b786f519d2346c1fe8cf709ae19cc1f98c8089cf13542738d13063e33dc2eb8ce497f3343c0d0819f000a0e4c1c485e30bc2177c3618cef055a00fc1438ce51a2e33fc67d85150a1a146c26f84cb097213545fc4d239a7234f46aa8d23009212e43ac48fb91f6031e8b580c7082d367611482331b8123ee16c8cdd04aa1a742db84171b3a18dc2c98393071223ec8b582b1235123ee1c98389055a3f9c47d4d9d9b1230a26a8c381071e4a946a8939a9b130e041c792a527361b546a8c03f064930a6675822719ed0b6612a86030d260b646a88c289ab34b9432b4d518b6e18dc2ee83810a2a0e2428686570e4e1bec39e4c2990ba1f6620b8d070466387a16cc85d082e0b643ec80d31a89257e2ee86568fb3177412a86030d2614541c489090bba0954301869307020e4c13b85c10342067c002850d071e146c0ce86fb09921f640ff832511da195c0c986ed0dde05aa3ecc5dd03ce004493642d9882e217412a860307020e4c13b85c10342067c00281e70a1a146c67d8d070bba112416c80250b4a00fc0f98ce5099612e43ec8d5119dd1f6667f819b0a2a146c9288f650dd2338468b84df009a13543ac8c2901f22baa16cc44919fe17740d0819f000a33ec2e0869307020e24286851b00223544677925103fe3d941818ce119ee013416c86fb1a360ff42648d1307e612dc4af42d999ee0cac67f819f0a2a0e241c7851b033a345c26f834f09aa493c0b189c10fb205b416c87b306cd354610d8cf681c303840698d40818f031c0698d1e92131cf432b48f5808248d242ec417046e2172476c19f033600fc093485d846a33da20bc4171c0237c442e823919e5217620b8e011be221740f388f490bb105c7008d311be20e041c483fb030a067c0d088ed10ba009401a88f5845e36f242ec19b033a212442781c910b923b60cf819b0a1a146c0d0806f004a103c2c78df5045e36f40ff88ed1b12132c0d284b9113d23b62088df9081e37d428a8189063e046c6ce93971c1a135c25b89b08adb36f410c8dd0882f34c428f819f0a1a068420b88ed004a103c6fa88f51bfa12242358dfd0a2a143470985750ada261247acd3108aa)) (q (ReplayFast.packedGroup 6 0xf7c9c34c2d8abe15e2614c1b12722027a51ed119036201dc8c64a3b87b21cca517c555257125be2ae83e70e79242629d888b894215d2361c3bd25e5140632880a48667448439a87310a020ccc3da469f879a190c16388168c6715941f6873c8bb31b6c97b45d782960f941a545d38daa1c922b6c3b50a2b0f7c1ff4503855a0ac403b92d289cf18cc20244c787d6194439d44bb8d9e16921f9c6eb24d50dce1f68565014a1cf4326926a867f0fb482f433d867e0dcc19e437186e20dbc28140ed81da3faa1c4c041098d02ae2d480aa8703015c075818902cd095674f82131d39094e7b78f83042e3a820d0c47d0c6903861f9896e818f00648e840278d86009c0638253019700ec07040c7818e032c6148cf28197032c6ce8dbc819708b41148df0804f1b0c0638027019606841c082550c82032c13788eb00121a7c1c9838922d635021c0c0cb018e068437d88eb007e15b212ac69f0a2a0e2412a86030bba242212ac0cb097637a41108e26819712ec28f850d07020954065841100ce11142248d3d1c4e08b46e5803b09123562065c38104aa031c065851f1a5a143428a851b1afe139c25d42558bc6406414f801900c6095410544e7817a35321c0c3810bc634b425d819f0a2a0e241c7851b033a139c475826f007e00ec3b5800924a235648e28d5108921bec26f834f02c605b469180bd1ad6360c6b88d6d1aba174c26a85d689cf178c69684bb09ce17640339147252d176606380cb1475139e69684bb018e17646b084e7019628ba273cdcd0712145432087410bc6146c0339297230a138c0a984e714b61cbc6e745d98712145432087410d3e12ec11685d9089238b470d8c7f1c61176606380cb097608b4696888a8197066c13980cb014200f424184588703178c69684bb0656494400485d90702360c05e80cb1aa90e062db869f0976178c195820b053e494400488eb0a2a146c94b806309c234b41c083890a1a1bec393873f0df2166c31b82731477222c1168d61145f02f4693488b9a6a35aa2eccd2d0a3e145419585e304160a7c928800909760e24286851b0dbe1d042ec8d7f017a032c6a645d98bc60cac9288063252e17643978db3066238c22ecc5150a3613842ec84d9197d176628a851b09c2369426a8cbe897717642f180c70a3e14541c4850d0a3633dc25d8ce900c61dbc92692511a2e1d04687832b0ba6222c26984df082211142248d3d19f6340c2eb8ce5007233742448d1b08d61cbc64c488b8bc6461467f84d5249a343c65f872f1a3512ee0638cf70bb2178c1c08515071e146c09884bb06560d64198929724a2345c67f84e100121bec26b88eb0646307a25dc1310bb2031c28a851b0976222c94b8cff09c2135c627488b818e3204675813119ee1a7c0cf838103360e24286838f069e1bec37a86ef1a260c8c68d8727061e222c096804119f612dc6188c2f0e8630b2445c0c70a1a146c264844519fe135c60f44bb99ee05dc0988381071214341c7851b19ca0644445834f0df6344c266832509760c44517488b8262145428d929719fe138426b8a3c8bb3031c1c4850d071e146c67785d919d2341c672817119ee06841a58191042a0cb4475876b1116132c25c8a3a9a0f031c68345d9818e1764683c1a1190300fc47545d9818e17640d0876b808623aa2ecc0c719ca33ec2b681a111d6002437d8cf719de067c1c4838f033a0d3468b816b065e176426985d68adb031c1c0838f03420c9413792a4804f009c361428584e6120c0504027818e009c142856d1ac50a1667b8c811a0d009e0638d0b03de1704475826f007e00ec01381fb06060a143508f551a8a222c67b8ce519ba341c0c0882709721daa6a2cd671aea02f46a24d75847234d605e8d34850b342c69682849a17342c6838cef044633da6b3cd77047235aa6acc26f0d3e362431d4c7f8e5e19c466441a19ace33ac677821519ed032e0cd81a101951d763ae8c7e9a17342c6ac4d679ace08b41108db69acf375410b8dc09ac7387c1188dc08adb08e42b64d599c3e08946ea4d0b847208846f04c81845e08e4675456d9a0e08b46e341cb82a6063a063c1cb018e347c28a850d0ada36ac6e284550aee356410a804b1a1601b48b58c809ab3143428a85771bba342c036916b019a358a2b6c56d00b207a40cf819b034206748f082d900de00922b6c38907020ffa0e5c1a1033a072c8928d6a8397031c0cd81a1017e34d401880cb84e6026a063c0c700aa072c6f880cb1ad5072e063805900aa00240e58253019a032c6ba8dfc8397358c10d8d6681c3170413a81fc818f031c01880e107120e041fd819f0342072c01281e91ab215b20e5c38907020fec16c41c9839607240ea88a4839722540e5896883bb231444381dd11b535660cf819b0a2a14340d0819d08aa15dc6bd8d59004a365446d4dc59b8e08546f04dab9b5608bc1118db69b57370410c8dd49b2b071c0e888949af7066c0ce86249aeb120c8ee4d59833606746a4c8a3038e2362698c4d7066a313a070c27501c1347e01a88ea9a17066c0ce857e8adb392c2b68e0091db179432d48eb84de4cfa361c6c31cc223ac6e488ed1a161154736822f1c4523b668f88eb91d600d4685803b01a23522475c8ed063e23ac73686c31cc2112472984551a1601244768d9502fe356471f84b90df61d6401748ed91d6) (ReplayFast.packedGroup 6 0x4a7e94f80af00ae06ea9edc50527b344b49ebd24703294f5608990f126891f8e23a87e30ff1465e8cb8c4306be29126a0cd41194d485690a8cc0a7a7088c76e53d19a2a1c5c68653cf8c2a329a82dc247011e416a128c2510e3535366a68b9f05aa320a9d5c61127554f362129188a797321c85853c98b7a18da9e3c5f526714f164b3874713a14f0e0f581e905594f061d582d50c222084978d22f0e350cde9788336a72b02cc9ca53bf8b8218da9dec6e10e6d343e17b86d90d9e343a92dc71324b548861529220a777109426441598b2618da0aac15902aa00929dcc2b105564ede2f49250a76b0fb470653b3801202d2125c07d049504be2a5819b262e04bc30180a4a763151c202861f025d48460429210a75f0224309852d08ed26160cd914d0a922612878d3ad21e20c829d6c3210b8a0c929d5c3ab04c24e7691787209a6b0bdc69a4db39b664e745f053a98d7e1c8429786db17f54e9e299860f0e414e9619185c11ba14e8e044861504bd4e8667d838526654e7e11f8ceaa73b0b1415e8b9e8a6b14d4043847685230f5c3cc8290a73708fc12d53998bfe1c1a9cbc3d70c860a52683c3df225933ae1d58ceb245e341a9c9c3cf07ae317a9b1c22f20e93986730834e9d7b3b4475e822f1dad4cfe28c850b09953c1e2378f06a67317b437f447789320b241eb864308ed4c0e16b82db1905471640c803123894ba6981902d25d23b9a981d303044a08c480848019012200298cc26d064104be3868633014a15942f2812ea6073afc10c8ece8cb317a432c52f7870a0ffa979c3b70daa174c1378322a5cb14440468080a5bf08cc11b821d21094b762fa8704895f12bc37386cf05f54b4e37d818906494b0e17b834aa57306fc02e912c823b0edc08e809303554a7e0388819006606aa94cc82b224228ba942c50f037d482e90581baa507158c706527ba4f233e411a8d08a4f333d46f982391c0549b66f98dd3044233d28d0d1a11db93a9674e8ea3045e3a92730c5ed1cc149ae02a8071001602c292fc055241501d60b08074a4bb015494c524da1163b741169022a477015c0b35209a5da4d8439d51dd801a059a702c5651c09474602c92509c27023470951c5802602726e4c3eb1b9146ce3778632a1bb12dc86e51a78aaa33fa090c54502410d4e9b083530206018c27251a19d9a0864781519786ca0d7451f50d7a1ae31728bcc6d5270145be1dd9102a2d718ac2e95147870a38328a2c14d031d449e36d811b064d12ee71f84bb064d372632a86531b9119263098ca886e702943248372825f4534097482f87da15944175125870e09fa881c6290809435e1018bfea18b0fb42b28e26a0bf015402e818c820b1b7c3804101820a000c0804fe78a0e145c2474ea186ba250a73fc3b707d24d1489f808d0126141428587f3033e009273dc46f21ad39b61c283209be30b846f84e6180be46a2718c713048a0e620fac3b703ea1b64191433387723dfc9a2913f0a0a148c38e86bf19f64e0c1c28e3085230ccc1484e5d8e8e33123b2c1490ec9394e308823f04b9392e1018f849c7f07d436c83269c77050c9754e37895248ea718d12d0076481a0cfc19f05f24512716c28f06ee0d026eac0af1ba907ce0f98117064d389e70693449c47127c7ba4e1f83e6477a70dd2090012481a709c0930049383689680771acd38262b2865e9c0b0e648968e0180fa359a6fed1790c2d0436086811d004937e6212848a9beb12442674df1898e1bac32891a507d609046e04de987920f2c58f4de588c6359a417c82f00be465a6e2c5892509350668d8bad1a8237126f0c06323513776101835d20d9358631986ef1ac10e4e1c6837f072636f26eac0ad00491af6084802485f70bec35e475d8eba12f26e8c323064a00fc0fe4dcf9392272c2d24dcd8c222eb23e6c6bf0db61c743e6852f15d9372e5bc8d1b16ad25161ae89449b930edc8a2915505f616926e3c2031f05371664e87f9177937061568d9d0561362688c8d89036136f68aa9283073136de1e583c7167536ce16282d1170936ae01d91089aef0f246bb4da580c2116a6cec05f24a1362601c809e9b0706c488c8039240d35ee83b871720f135de1e38bda9aeb031c2d2801f016935c6207841108ad35b61cc9155048a16926b5cbf101522d8a6b3c1bf225a017405a4d63807a10b26b0c56507da18cc0df912d0dda017494f4d5d8036059a0a0c45f0282115a6acc0590205355625292152189354621284869a9b0b741688bc69a8b18cc47680a48e8315941f687409a8314bc308871e824304840d94d3d8caa169251ec5451479341e30a8d0681330ef404c827c9a6b0f941cc4d2d848a182a693c03b234133a61dc8ce89a47183c24c91271a37183c99c4d17892207f401a845e9a2710942674d0f8b4a342c103834c9a171ba437985a49a0f0224130464f87724462325c64b0c9e169234fc74b0d3d340e0cd93928c7f002c31f4cff87ae4c0a055c5cb015533ee1dc92dc99ef0efc96f4cf3805a440a51dc559147528be1e98a2e8ba70eec2e944ff8a5e13fa25ec02d097933be02b927a99d70eac98c4ce98a8a4b0a672c53d25e933761ef904c8fef066c3fb47f3833a1fca18ec3b3035d03b618e80ec8713170c1c44c81882234f2248c043092131fe1da936290ff010c43f4c4f87c246cc92e873c9863)))) (q (q (q (ReplayFast.packedGroup 6 0x31c40ec8ae3228226643d0837d03de36223d0d45f27960d8461041ef83da07ba398c1051a9a321c1758dcc861f0414901429787420d5c27f9143239107be1be82fd0fee3752082c1ef10520ec4660840307fe0adc1e283df07b604145bd8c5d17fe435c0e385590152190c57d91230526446c66887a10f3e32a43c3884109320d4c0dc873702621b7c19884e50e0a1124841410587620ffc1ed83df078a0e1420182b710520c3c14b810522361f343988bd30eeb044c98c93448e631d0c32182030e622cbc3ba8b568f9b1d0c6028bdb18961dd69a285330c1e020c23b41058e8630cc98786430406500c082873181524d2c8998292820b190c3a18a7b075a14dc52687cd064a03dc3ba81050e611dd641e88410eea1e7c0d380bf05252936321882b106644843cc875f0e620a4c36f80cd0d1a17c438247c98db64b5214bc82908060adc1d883ff078a0f7c1ed830f0e860e9c3e4911b063a29341788359052e2fec5f5852f0d82183c8b290f301ee09cc0d54a4d8e862f6c9f68c4a8f9330cc9878359052f080c14b430f8e86288c2bf947b0c86080c88d829706be2834526855925910a5e3a1829725da422a0f7c7c9080607bc5bd81c715f60a461d9871a83df100c15b87c9242633043a181ef161a071c1ec855915260ecc18e83ff177a0f745c28643015233fc41e8841105a1e7c27f829517160db47bf92cf1a8107be3e492131982470c18781ef07ba4ccc1ff8b2f07664aa20f7c61107561d0c20182b7280e0ecc18e83ff070a4ebc1488bd302264d149d0832101064ea40f79476a75f30145ed8c591efe4ebc625540787561d0c6198291261f2b1c0e38b3a861f470c66086110e86100c15b830305d20f741ff83b303e20c3c9878359158d470e3e483db253a4ccc1d991c328072cbc954c1c71571470e94e83b306fa0f6c660874308060adc3e481f1261e29ec2ac87430c22501c12f80d9017e470c51d94032551470e41e8841105a1d7c8e1868f0d7e17c43835477a45e097a619cb1f038e2a923e4ccc307be0ffc1d9947724264ccc6188cc10e8651f46028c3317161f2455c547d99820f7ca3b9333176a1d0c3088c5103e20d6418747c9a5321f22a3bd213253a100c1be945f05d1484ea3b921294632cbc0e68a3094472c7c0e68a22a8f72cec0e68a3ea8ef51dca3cc3b30a2951de57181d714a951d651881d715710a46321870b0c2208fc148878f10264c6c06c868aa8e7286c0eb8a92a8e329940eb8afaa8df2a940eb8a22a8db2b1c0eb8a3ea8d70544a34c05503251dce018818a860f065c3b98307034d519e8cb90b0a8cb475c9dc540987a64ef29aec3b1253948460f89037281207ec31792108e374d741ff430fa1e64cac824424f8746093c18783050e35518e866932b0e495186252804aa8bf175c14e938aa8bb0ed4963545b876a4af2a2cc39d0631373632e941921a12f26a168c208c9337343248bc8a8af02540d65455873a0e7c5c55453a7223752a28c14b031d513e13982eaa89b0e84967544b87421c7a9c7d169272230a4903938ea8931b9ca24461d8dce1bc430e54498de2186a35cc5eb0d7137962888de4a88f1e04a22c23f07461d6a316c3b31ef902663168098a8871b045b64721874e1c82a20c35b0631159e2b38520a87f4d9c9c8812a9ca718441d5882d0f2213f438f4791847e0eac38487910eb60c14729543d8dea1c029e7cdcd19522f243098cd49b9b4f3c3078dcca79f4f3c5e344e7877e139a42ec3bf10b94e5600e8017272950964e79425077e0e62a1dc1ff04f550e62a08425091d5036a068c5ca86f170431a5435803a005c05854338036005405a52498dda4922a18c35b06754ade1e792b6a85f00e4092542d86ae3142a15c2ff06990c5e1788316a8531d1c66154278b32167c32b54258b42008c18054238036003404e5421803602729dec5552779507e1d38d1aa83b1bd438253c5a78a2732a0dc3df22e94af62a192bca8332fc43218cc08987130c09454178c521c8a9a4c62f07e50de69a483788c5f151c31754158da61c02a09c0a5054646d2a08c60d26a518be31786058da21c8a202c547080a1c9c30f862f0c0917862f085a4a5271b4c3914307861a0c1c949825a8ee70e8c3b9540fa7262f6c1e98c00a81b310c3a88c5a854f2f843a88bfc84970a9c12547738ee61de43da879523df0ddc182825a8f7b0f4c37091ef145d1c6e3de88370e3539869c5814b1cc2175aa05c5bb03fd21ee17f86cd10f5502679f9237206d500e3c086df105a500c8e154078f1e1e5489088331476470c36f9402852f1d0c32190f685270a5c1ba8292a52b1bd40a992950d221392a00c6ef280246926fcc49f1bf13de61168f78a80b4f3428b91ba9ad735ac05b8f90a8071afc3805401869a0d3c2f4814f23514d7e07f935ea7ff1b5c3668d3ca7fb42ac33b90a8a7f71b5c38353f98ea242c220fc043083d16de2db8706a7ef015405a53f5a7ea30141b08c42a7eb0d641ae8c0ca7e7003400a8070a7e31b5c2d253ef86b2422a9f6c499260d4fae13e82790076460a364c415081e1322362c3bb07fd160636485810d8934f63298d3ca3bb4f8c8ee809ea7d30e7c13046839dde3b943418ee6a7cf002409353e585620ab402f91d6a7c7004c004809ea7c34e9439253df803e004404d529f87d24a7a9eec3b927a9) (ReplayFast.packedGroup 6 0x19240d483bd02f2236c50181f7020a1c3c0cd915505da09041cc82fd040b0ef43779239040a384c0d84985820a469437781a90c920ef4a008705071a17e4380926127d5192646d930302f206a408282ef198227241e08a031906329c0f8898527ea192439881f920492616377898499a307c46064ca7973e07445864c83981a07445974af991b64c0c0bc8d6a939306a44b488db05de4c0c4e44205829e08141a84985930a27266388c21176a0d846e64985a19a4a9437f4969a46e4aac0d548ed8a8a06c246dc10503521e761d992e28c1350d466885a4854f16dc63881d1054d16de64181d116f10cf60788398854f1d445bd41f791b607444b44179820a1c3c0d48565014a190409781f70c5a4c0c2db83ed037e46d40cd8179054e0ee4089934522aa01dc3b2803103290a9e08291b3035207dc3169303054e4fd485842a7835204143878633014a0fb48da85650c8204bc0fb862d260616dc0bc81bf028603c430483bd236604c405386df054e194c19e873111da2be44e6875113910cf6324863b194e48542528cd5178e185486042a7a81a4c0c4c282a705261e743d793f506790a9e1538bfe930b503486b8203054d18260cd9155073218244c2824a82f304141f682b3236606a42b2812f03ee18b498181bf257209ec73f80eb232e519c76f8fc702f246ba4e5c545099504be1f6819b0e1e0f048aa812e8c9318ec32484a5242a43020fbc10503ee298a4c2c8ed1147024c08881aa8b6f26144e789cb12d251344e789cb0ea225a213dc3ed23660acc0b340f1868a03c20fbd479035304140d48eb10e520ccc7a488a31f3e4c0c2b2865f014a46d4154863307da06fc95c86e504f6002c6b381f71a7909ee0a185e50eca375447691d500ee49842c5913d287507de0fb827b0bfa4ba213dc1f7006209ec2de85b69d2f3cdc74b80d71dc93e7e758833314c604127bcc30d1fc9228e45181d912cd3d2645281d912d13ac60d492e102091ade36080ff1d6118c600593b2804f4e5412087150e1e09e413b860d0c6218849f280270caa0e64a1285a50d761adc39e85050e4d3a960058009016539fe9f9923a9a9b00d40384d41803600540584cd1818e007c0584ca99d4a08e47bc4c859ee23e7c1188ea494c7504c17647bf9f823f5410c8fb68c073e147b882191f3d0a5631886d10e4906a614a8105066632a439485650cbe0fb40528a631a9a06a43df8cd10776174c6428603233533466688d4127ea4cac95293fd24211efe19991b5014a1ca42b2865f05520fb40df8cd11cfe0eec36a85d3064e32140c487bf25d139fe6a093f51b9b07c481248ed9baa23b26a0cab903b23032654d41305d532160ce870f22aa4ec230fc61f269103c607887c683530a541998295190a04140d482950aca197c53182ef1a9a35045688ca927f135060ec8c70990b2bec0ec8c8499a32e7c0ec8a9295f325a44b38dd494c7320c0ec8af88f8f1aec1804295852a1f1c5714295820a0a5420147c7838e2d8a14ad41305d106a6394857f020a51c40d4823da826100a0d4c1a928e604141f08565037e04c48da80a728de0ba411e8401075e51d211ec2d507561c2405286410c661b7c11f91b328da0bc41e79195052a065c3ce89f30f5e50c20d4caf903ae298a082ccc5020a08f466881a909ce33dc66082dd0e9635520d4c10519a245a40418d4126ce03dc98b860d27021afc9b4823d03a206a46a68cc10e9637343e38b0d165e0d8493247c7a6d20f040cd870d07d245549c38999176a1e2c1cf87c69b9b0bac3a58dcc99a3334411e4d41a41a08f25e4c3d30dc24ef48f68338928b4af4a1f430f874a0c3a3c5d367020e514c9c5430f8a624ac211ecc71035304141da830f128a4a746a08829281e2f24984882918660b2432183b5253a4c3c9aa8403070a4bcca01820306b20bc40d48e7f04e63d2406880bf05261e743c587af047a0ce42f886df0e093d2679892ed1e9139fe87792ed210d06a69aa838508064bcc1c383b5257a20a4273929d0e1a18349a987250a0e141428481a9221e422c33e86771cfd443e0818d5900c6062a73fd083210a11540ca41a9863e09fc0d48039284135060828c87a6ae3176174840298b7065c0cc8a7a979315b40824945861e25140824a3185d21002511c2e90c5925161da870b08060ffc15b83c507be0f6c1ee8a230afe51ec9c0931719ee4d9c8b486bf0c1a47e407b8083128a1b545184945847e0bc41d19111263606643c98a0d0f4e5102187c105076a1c2c187929d18b60f4c1da929d18b6100c1ff82b707be0f748e58b7917fa4c5c67b916926d206643068bc7010630e411f83a305e24442187c3b50a2a47da0f7d31104bd041666181050f9a2f22082c1ef061e33040828c87033a317412083e9270e2f241d082dd19a20ef488d9215094a39ac8749155073235044a28e7f0f8d35060ce83e91cd645549c5865f05fa141488c811113323752668c1d915c532a61ae8ac698bb07bc0828c870cba50645e481d915c6446c90a84a5221d2f260828c7083df04140f78a4d98e21f360e88b628e631524088945686670ccc0ec81d114f50cce56881c7169107be0828d4d061e321c39883e9270e07bc63881d907422b8c6288cb90f8e28bc8ae83328f8f0f346288cb917921e863e38a2e83df1cc40828d4d061e4e2c32f80ad0a0a)) (q (ReplayFast.packedGroup 6 0x1bec431876f24da08cc10e8dd690c7218c1198e0f1b3e061c2d984b709e5218e7158da10b6612dc0ba84f2902738441198e2e8faf4b0c351921f056e03042dd85f1092610bc38987110a26142c38683910a32079c2fc85a5018e007c00881fd281609b4364887913721f5c6718ce7131201ac3a188630d1a204c890934b1196329c4c19409234e24f4a2f890c99cf007c6738d4f1a6e40641108d2e99cf11bc05e8e431ef635ba671c7130e1e474a4dcc70d0e1e263c4ef89bd0c1e390425c84b71b2e0c7c73e4879885e144c28c898700d621e44dc84df13821354723802f08de355a4dcc70d13ae0e4437d8cfb1152021c6a58d5b0e2e354a3ebc5d5009210d43eb917d13721bec67186671c82496473e4ce39c9a496474649b98d46012438684a512fe26942b4860f00d6455c01746739c1608746f540c188aa26e434e921f01961c4c3878cdf12be33d42dd8713072a1c441c581e71a22030467185f90b4a35d46e08cf919ea0e0c68e92c70ce603824dcc4551a1a33f42d88ce71a2a33f42dd87130e22142c386851903ce4b5468c85df0b4a347426493d1096e26e296acd1519fa16ec21787130e22144c285851903ce1b7c26484df096e13544d892cf8bf21692673ccfd063e339c37d8cf91a32135493b52c98d3a18d2961c4870a3a142c90f880b091d121e28e850b0912032c24352bf84363872958cdff043e377a954cdd9043e37da949c51d0a161dac8ca848ca51b358c6f182211c414a0630086650c2d49ee90f8df6a4f333c410f8cf48bc3079c2dd85e0a4cb1a6c32b51d38cae39e2786ce731c7a39d46c986b123a500a60148f0c9ac71c4c38884111ac510c626a8430a49b1a1c3378e0a83431c4c38686630d0e19ec68281a11a1909d6389870d005e355c13a93be8bc31c4c38884110bc148e601d826d240d487e350921e884311bc210521f8e261c3490f52318e261c3433186651a1a487e13793be8667189419952159bbe014c72752138e261c440f3840f0b8e16922d7c5af096e11a420e4e458b5a16ac7225211876a1c9a906c04d2501480e46d8d66a3f34ccc09651ed876606aa8e9c3110eb9472e1d882e5080137263878dc8a3870eec29e92bea35f0f8439e519b8abe0f7c0df44f3a326135c2c184f30d8e206c3f54eb3830e06047594ecda49a08847664edd84363b72766c2151d993a867508966a32f085483e519584da1242405c26d1b551fee237802b10161fea8b2c751227f1d0c63b5045a15a12dc8515039a08a12dc81c513d8ec64c12893c53b256943e629d92f4a1bb437487c4efb8a82123a778cef1096e3bea76ac2151da923b61d988ec977f2efc30a8c9ea21f076c53e510b8a2a100c1d882e8a1af0ffc94e83e10df13b6686b8ec91dee085476c50d7a1ae08b4110901ca1af410410b9086a19b1504264509da1e641a410a909ca18300549f34ef59dea4cca83ac5390992143c2bc5067876a1c92823c539225506a6005800900de06a2821c3e90aca46d40df81431ba9187e2a1861f0c6540fe1da9102a0370fac39d4ca987b206e2642cca91909402610581030b12419a7f2c54526ed18fe0cd863e852b0efc14a465587a2195271dc10b1c752f5629c8c2c8a074f0c28143d387a62f52364c6db0d9240247b99231099d2f761e683c9078e2f727eac3ab0e393f060a9928c9beb046c36d8df5224d08360f4820c85f3042417c4fb78b8610b27cfc063243d0fbe1f783989e93004c004809a9ac717bc2d24485890a358a79bc76f09bd3bd61c2837b0645387e00d800d013d03be077812684f30edc13c8e1f04f93b5e2a5872a9cf739ec93c4ec7875e474a090c3b9024134d60ce8d349cf749ec11982371c410436086911899ab39ec66a4af985ae2be275ec5c10c790be625882f89d63152c8b4807718510d0697c83409d2f14ac293852515a93a4e74b8f3701b2038c7494e7ba5be39ec10f82351da139ee96f8ed704363bd2709c549090d37360438a6c96eb2c2c5ba861516a90be617c910a9b9714a4295852715b902c60058009016135b61db8d6c9ad739ec87246bd80721af26b1c5bf1ac53576044808514e535566aa8d6b1aba08641188ebc9ad7355411c82231d7935767608225202535566aa8d5d042a08b475e4d5da10a085c77a4d55a07e406c1108ec699ab3354836907504723b3a66accd51dce088c76f4cd5844a08848544ca7829a138202fc05d00be4b0a641c2d1058a2c0257cc2cd16090ce61e78338939315a450149859dbe05fc7e348db802635723bac015001204b232ac557027606e2324c6cd27e1150e2a192928c4f410c39790468b6f0dec39e44bb833a0cf40e142a7a702189c98b41f789224cac91b848a8353462c0ca417999fe457468d4105a2ba1c7a013c02702f2236c50181a91efe4da42db9303020a0a9c6aa4105804e05e446d8a0303520ee489f850502264d140fb810505da0bbc3ba826d26da07b432986550975009e46d930302f2041401383e707d60bb49fa8d6a840b16f49be8634804f236c98181790352041432483bd0b6e446c10293f5130a35541538295272207fc0138af8930b236c0bc820527ea19240d4911b190633dc15388db260605e463881d1073a36dc5bd91511b9508164e4817911b607dc50181050e1e06a40cd8649077a45543779239130a446408382049393) (ReplayFast.packedGroup 6 0x1c3428c84c9096e328213cc7171cd5031e0228e4f0bc2397c24380c681c316b425e875d22fa160c93f40c7807607f491b8383072238749d68239046a34146ff843109e502e66fe8420808b02e40228278818717140fe80351c3a08e468240458172121c2dd80450e261c3406340458b76030c02280b9085e1c4c38881e71cc603842d285df0bc639a46ef9215086a350c6d5826d257e37fa21ac5b108421f2c8e3924e81c3030c05c8e63008a16ec24380e11a4e350c237897e81c3030c05c8e6b018602e473184351cca37fc335838307161aac70e83fd01c110d62ff87130bba1c3c32b40c38e261c3c06184350bba19ea371cd33043e34ba2edc29f0bd21982067cd791ad2087c6b240c3808a033c06186630bb639e40658d4f0bfe39c42e787ba8bb7011423480c3019e02e424385db194e39c22edc6630e261c440f385bb18f1030e06780b9008a121c389871103ce185c73c846919c639c42dd80c31c161a044c392ce818716ec30b8e790b62349c6a784210f96471c06180d51a21030e2dd8d271a9e1474289850b0a32176c0618d7e8bb700d4a0583830722134402a8deb1a9a176c029924f0dc63a1c9698dae99c7011406780b9090e185c73c84690cf23252653c5f10869204613684f303f2450405046178e261c34a1b45d59a8e036c70140cf8172121c02280cf086b02e413cc42f08ad033e389871103ce16ec2fc85a512fe11a423585ff0e261c3431a899f1a9619d46938e06808b02e424387130e1a185c71e85bb008a3904063c5ff0c69011630b8e3d017238e4389870f008a198c334895f1c8501160638e430baa02e406786171c7a16ec71c84870e261c440f38c79194e11b44088d3b0fb601dc43584351bb2011402480510bc6367467e8da31a9a052c05940c7819e183430b8e3d0b7602e471c84870e260e54388838303ce17742d2801103fa031c69d827d08da1a644c340c78c2e38f42dd81e70e221c4c2ee85a5002207fc0fe8f651bb2031c05c8487072a142c6938df7043a33f46a6914104f1329e30b8e3d0b7602e471c84870e261c440f38c7908da34ec6938df7194e17242ee85e31c8637643009262994f1c4c38885a50bfe267a63ccc9512fe17dc2d240cf8c2e38f42dd80b91c7235bc06780c31bee349c69d467b8bfe195a30bc0b91c72121c2e786171ade48343ed88050cf637dc3e892571c811f46389870d0b8209bc31e46178c2e1ece6fb867b846a385a30bc5131c2e08e41118cfd1bb2015414e8d4d1ab2197c05b44f384da05a2218c11301411086015842086cf11a42358d9701963492060c5ff1ae102e6060842f0172116a192cd0d046e381a140d3d11a3902e606080350502171418f81fd064a02e42d683671b1a088c11a8d851b16487c894826d1b2e366469280ab00563c1a05cc0c1006a0a0418f83250b9e385c6738223046a37646fb91290882390c05587fd238e1b8c7628da3017235ba1b3c0c105020c7c19285cf0b5a209c3e5917d238e1ffc37185f306ce10c46538dd71c66087c33b8d211be510c62188e2e86cf030401a8281063e17148c18303064a16b42e7882722fa1ffc2f986630f96471c37184b903fa1474285823503020004915856906ce384490f826d091e12921b3c2350446329c6e98def243e19dc6f34325a67e38f46c984b9064900060c084d500021d62192ce210706144c1c5850b1cee0ffc2bc857107ea31ea140c03501821c441c1850b0e1e0e4428c84c9050238f473985b31c4213cc6d48617064a364c78681ff19e6060493b83110b121f4494d84d30df21ecc19581e506cd185e02b81891a9913ce71084b70b6610bc1c185130716146409884d7137205dc27085db0baa13cc6f18e7106c244a41fd8c788503185c2e7867b0dc636c401a8e2b044608d46f68e0f0ede487c8948e7d08820a04742467b8fb620147158223046a37b4707921f225239f40558e848c2f19ec30b8ce30b9e1b8c3ed88050a3210bc289813109c21c441c5870f07220d2c37c85e51a32088c10f8e291be602ac690d21f1c4934666eb8dd9096e26e2671c67b0a32142c264803507060e446718d1900ae34846eb82351ba601c40c48325223236140fc831104da2ad40d28d2e9a43015c01a851d0706142c1c88223043e385c6f9921f1c4a01c40c483251b1a44640fc826d091e34dc23781a515a934666cd82231b41338e25b88128cf7391433d861781821bf2140ce45006a0e0c1c880ab0cca3b1430087ff100e338c0c4832503fe07e42c4824d04da0a0430b8d2108de35ba671c38b07220d3c6af829d1ab119ee2e785ed0ede19ec3718da1046a367c89482811b5e3b146af467b8b9e1f6c40285f3194e19ec67384b719c5339e70b8e41046a49ea33dc5cf0cca19ec67184b71c8644a46fb4ca78ede368411a8ca71b3e19948948dae99c705cc8c94ca79b3e487c6d649b982ee464a32cc69b0cb124f61108de290f34fcc09548638ffe02aa409cdd90446385a32cc7130e1e0a7c32c47d79a1a487c67a46c99c4a08e468640c18fae0304289842f0a321b7c26f85bb0e261c4428581e70bfe17e42d280c7003e0044a0586c9102637dc26a89b1097212dc6c5831f1c1d204e289842f0a321b7c26f84d505b62702060c7d7018216ec389871103ce17e42d280112816204c6fb82331c2d204e18180691026))) (q (q (ReplayFast.packedGroup 6 0x121c02280c71ca200a472a87d1086900a60228e35018e394406180b90e261c3c014917d046e08943ff8dfb1bb6176c0558e56818f134405cc0c30926121c02287130e22079c05c85bb0bc238d406380cf1caa11a463c40cf8186124c24385ff0c2d031e02280b90bc2031c6fd80c30926121c33186810c2e3952063c0b9008a17846809271049a38d42dd80c30926121c389870f03ce1f446938e551a7e16c423484210f9e202406386630cd210c2063c7130e2249f472b85dd0d32261c2d240b98186011405c8d01018e036469f40c7818e00d40618493090e142c40840c7808a39442c18dfa8173030c249848703ce02e406380cf1a1a17043e88d6324f1038610f8cf0819f033c14680e11c0e08d471240e1819e0a0414682891a960a6c0f387110e26104473c85e70b4a171473e85ad00b600d40618493090e4064279826d1bce07e405082570606044c0708366853700d40618493090e142c34388111c0d0a260678281051a1c4c73c85e70b5a030c387905722fa1ffc3ab805b0be617441448de6851b10440618493090e1c4c38881e70b821f446b185a50bce0a32140c4110e261c440f38e411c8617042f385a4819f030c249848703ce033c72085c10fa2358c95440cf8b96030c33785ad0be61ffc8be905700b600d42088493090e079c06780cb0b821f446b186e2819f0e0c2858d4b050203346be40c78172030c24984871cde032c3e885d4817310440618493090e1c4c388850b0a32079c05c80c7019e38f473884690bce16942e28e73099212dc24985130a1615dc19240cf819e390c40991290f65033e067805b0513079c6b185c5252e17bc14d9184819f030c23486790c1a104424984870e261c44285851903ce0a2414685e70b4a17140678ded099212dc3568c9e819f174410f80cf1c1d0a366f5821f1c150a2614480c30926121c06680d91b0248e46a74289818611a433c85a90822124c24387130e22079c2f385a50b8a095c6f6850b0e1a146426484b719421c5c6f742578ba2088c82a841d096e1f2a063c0b90822030c389871103ce34246888cfd0bce16942e28d15018e033e92b87ff22fa16ba063cd090ba233c403390191cf502e606180b91a1233f42e580c719ea033c66f866b20ad033e0618cfd1a4e171433d8d14818f02e415b8e7a8173030c33486410c1a104424984870706142c0f3803500b602e42d480c7056e1aa412b84690ff6033c14085810b8a19ec6a940cf856e19041ca838b05621a445f68289019d095e15b805b0cd21904208839507060e2c285825705020ac4348821f1bb10a0603b91df00e20094083911884af0adc3068395070609f469d846d04ae2eba063c0b90b96030c33486010926121c32c85c50502031c05587fd101a0a346b7923901b234ea146c64705060a343488dd8818f030c24984870cb2171414080b90b96031c061867b08d216a401a86690926121c1c8880722fa49f482b824d1aa607e42798cfb014119ee33d85ae8cd745f406342818cd2190430684930a1614646fb86a91c1e11a41404659817200d406186690c821834249848703fa16041368df70d5211a464a4581806a07f412685a90186160469d846d015620049404581806a07f412685cb0b52030c2349281100e031e3ff9256817300d406186690c02183471e85b108d2031c701858103fa349c12680b91a8d16062e28e73018638f423486690c82183424984870a16146426484b70d4a327a192c56f1939031e71e86410186124c243850b0a320adc35480c70b8a39cc140c4c9096e327a063c0c30926121c15b86410716079c6b18d171bc6458c1438bec8187011406180c7050216041928e508b03178422a8d008503031c02282811ca213460228e190b76011411982211bf6376c2688d271ae602f469f4281818e17841408e210442378c2f08691053a03146bc42818bc2034e0348e7a818f031c06180d30be201141408e571c3208d411186588503112c68882811cf5034e06985808cb337ec32c8dda8b0301143ae40d3818e030c0698281047238a2140c7130e1e179c93240d380d219aa063c0c30be2034c3558e7b0186034c35585cb018e1994140886322fa160411c87cb9c2e38ac413831f1b19160606180c701a619942e586ab0502218c8be823924b2385a140c0c70b5249fc67e80c70b5218348be881b0842337c1368d27246e17141818d15096e0a042c0475d84723862355c0c70b5201142258e351bf602ac3ff917d103610844138d3f1b1e09b418f92371cb20c0c25b85810e2e396a33dd17d10c5034e06180d308960adc335c5f11cf5034e0228582818f01140638e55243e37ec0698e510b0708d470c44bd843e376a21ac2371bf5034e90f8dfb019634fc22a80d31a0110c64af8e56818f079c2f080c71cde170490f8d631c06378c10e832588963422063c0c7243e112c36440c783ce031c6b185c108960c92063c0c71ba6089422587d6818f087c11b844b19e1030e02281e7090e393c2f08e5f0186398c2e087d11ac64ac2061c0c31c72011472785e11cbe16b470e80c71cca02ac3ff917d0842350c1368279846a37fa063ce1d008a393c2f084351cbd030e0228e4f0bc2397c24380c71a8610c473182790186399a21ac2350472088c6ff8d052252377a218c7130e1a3af213cce3908de09e435f8e390a16) (ReplayFast.packedGroup 6 0x402143c59d0b1e18d4008801f013a0a1c4a98973112a183c3a180871ea625e46ca8685118a298c79d42878ea207644564275824214f43868413082a256416c81d10a42157c4684121a466163c2d081210abe0f7c2bc83ff0a7a14e41d7828c82430a1c29e89a504f20a1c29e853f0afa048414485390b1e168413a874305620a6c45842b18b1e16840e388e905371eac146c6dd0e0d0a2613a82818032007c05989a50022007c04e82810c1e232c0e38896850f15e42ae855b0b2e168414383b507fe0f6c99e42878af215742ad8287134a165c2d0870521ae0ecc4cf874311d2071c4584287934a09e42ce858f0c6a007c2bc80190166156c2cb80110b421c1486b83b1013e095c140cf57017e3eb213cc49d0af909d646f81c71151095e12b89870c2a240a12bc60f0c2223da126c55b09c108de1ef909a824316742c784810241087e2af821b8a7e15e2103c3e9270d0776282911883930ec441141c38b3a165c2c785a10386373c4e7874313a5070e0e187490e8a275a0e1c9db0e9e277a0d2c99f0e9e26920d0c9b713661d244de417b9306270430789c2824314f431a4101933e26ac3a5895881c714dc97d8ce081c30fa40df40db92fe12544cf40d38e1e15748a640c7834a05ec08040c38b12164c31c40b987664c72055c3ab0c2214a438f404583920772014c53d242100160218001190229c2000c029000a02e470e8001096a3eac9498dff008a08d472f4045817200140148001096a3eac9498dff1c3a484c2f1821b1bbd000605c80051c3a00a490985c9083e0c0c289838b072214640228e5f0bc2177c2f18e4f1cd2137c1a6921513721d640008da7030e36441c08d04808b02e40028e1d0052484c022831f1b2206040558e650bce17a42f28e4f242a1d6473440ab800a02e470e8279000a02e470e8045063e36440c08029083e0c0c8ca876b1a86398c05587ff0ed2069408040458172001470e80292426107c1818e670b56030c73280c7015608d40228e62818f001405c80292426107c1818e670b5638743ff881b0d8e1ac473485ed0446377a061c5e70bd217947279215018639a205cc0b90052107c063847d0db63eaa05cc0d301b602e4014841f018e124412685c7081e1c4c1ca871107061b6c7d5846708fe09f43648239044616a467891cd1a2248c4055880124f9036e01484510052036c7d5844f08fe34240688d4681b700a420f86db018d02e601480d30172113c71040d388a200a205cc0290172110c70c40b9818e0c7c0148d8d19f205fc2e3840f0e261c4402480b91c5e1f4c3ac87db096a20147d5822508fa375c36491cd015638a205cc0290172484a063c0292426114422780c71c42342499c893c818f00a422784512426031c67c8223267233c2063c029089e484c11c8703017317b41128dd6808b1dac6ff4005817200140149213008a17b4069876b018d011602280b90be2095c01440d39bce088c71240cf9cae13547434045817200a42e38045088e124c7d592932426033c2f68713081e1c448e685130a32137c92684910be2388c65d80d30e1e3324002841f01c2081c62986e101b609d2070cd5917e60b049568c7281a737ec26a8e10819f00a42498fab252602e4063c0c71be6088c6e940c7843e08d46eb40c38d62493c8ec86c6817301140148453000a39bc3b58e03038639442499213083e171c248840f0e261c4428985191c42086c6f191cd0bda39c473a84df0cea135465d8f75018501160028029242601143b58d0d1c4a1b241108e6f0bc6379a022c029242601142f18e7a808b00a490985c70172011467a81a10cea34242ee8d10808b02e406386870cea19cc01480452425031e05c80292426034c2ee8e0b0ce2385205cc0050052484c05c80c7019e381c06580d51a65033e01492130172033c06340458bba0112067c005043a379c06580d51a5d031e1ca838b19ea33c468485dd055a344414385f717e502e62f880d324f1001601485c703ce031c09080cf000a038405c8d0081c333d46848d6301c102e621780cf000a124c22e4005819e00a40909213038602e42f480051ca212f46fd40058052484c05c85e50bd2124430683950706048413e81c3000a0e2c1ca82ab09260e0c289850b0a32383426f85770502038c11b428199de0fec88c8332846f0e2c1c883551ba638446988d9e817300a4248860d072a0e0c090827d019e124c1c580b90d5200141588bf3058603346b440058052107c021840f072214640f380048387111c014400580aa01dc8eb8071000a1d9435e80f4819f00a409080c7242617242f885e10bba178c06784531a0233d46888cf10c020a1c933886a8243031c24980292426171c389871103ce4654949812108a6177466f8d1108da19a463c41218926144c2858577046e00a420f919509264a4c7d5812124260e0c289838b072211743e4881d0de61bc46a68e7f00aa070c2bf4257903a107a11bc02909264a4c7d5841f0b8e103c389851d072e144c28581e70d722072067c6810cd2380c2ee8e0a818f00a424980c72426171c0f385f900d24a3422e40c78be200a4063919501a5031e2898029081e079c2e3850b0e2614741cb8069092617c422e86b90c1a107c24680c3903a3eaa05cc6790cd239c2014c0c3092602e403480290bc2117a022c21d1bc500a605c80c30926)) (q (ReplayFast.packedGroup 6 0x25ba260c6b509821b72079c70f07da03ca107c55b041d175601e8485085a170c3954011802244ba2d4c0110c3d16960089042835300440d4410d802204322d0c0111ad91676008864882ab00440aa459780221d922c7c0112891160e008861c880b0044202458180221e2a2bbc0111a1d14760088d3c8a3300449ff450380223752279c0111b9112f60088dbc872700441c9437380220dca20ac01114791046008850287e700441f9440f80221b0a1fec0110c950d9e0088d0a86830044627415b8022056a16cc01123150a1e008937e850300449c642678022186a12fc0112319095e00891d4844f00442d2402580220092106c3af07f907062b086ed0e710696943834f020505ee00081a502f6370a0d2c001045e088c6dd417b845e08646eb4121824205ec5c4860f171905ee30a86111831048660d8b8f0c2630f206dc04922ad034e65f8bef0c8632ea067c38d06fe0c82060c1f104bd0116006924280470e74982401181a626640f28010803f157439c401192b2004412b401985920f5c9684011850e030406989990502104400c840f082a004400f83df186208341b3804505b2008c24d81db0bc6089c45888a10592469c2b683d70c86210445688170ebe1834307868d112e17c4274889f08b616a48c481892415008e14380d31332076c454401f824200460698999008a030488d8281041a0d9c00880d31332160414380db03a6147446588b911be1d2416483d70c86205c306860f0b06152c9a9401181820a0410683670762006400f83df1efa15b40e080c122360a1c2ce858f0c6a034c4cc81a518620b641ef8281041a0d9c0cd83b10b2e10440118019002216848a09119103e07fc90582670262052c0c486f906023b641cc817b019e13cc1a084bd123113ce4ed898f0c1e277a1a0c3d70c86252449982030dc20bc41a0441d87b63a02209c55119fd0836060882900460064008801f04190d9e1ee82df22c50a1e96c80c0844f22a43a483668183089c06080d3050d0d9e02288b08457468410b8231212d089e06080d3133251e41b341fda05607f4113822b042642120fec577042a4d8a060c5970032104c06091a924a24e2c14e84028183104c06085d706fa4a72060c413186213cc06080d30b3a165c2c785a10df215b40fe841d27be125431b85a9094912562ff870483fb034c4cc84130ada30c40ed81fd09d251e444f41fd8022163c0fe85a1081e25044d888a1092a1b7449785db06b240e2209c4f301a6266428c84130b0612542ea87450a39175606989990a32104c18e858f0b421b742c185d5002207f40e988bd11aa07c4360906a892b004400f84948bab074c45a44898e36100a209c0c10022007c8b4854b013e120c9a942d98aa2153c4e341a187c21cea060c0c10b3a163c20981a1081e12247098c870c6d095e06985e11331070e1d992c68343103c20884570182175406981c301a626642ea80c1008a103c208845924e2012c2ce858f0c721054a2d93530ba6419c12b85050df6068426f84e90bb5095e008840f003e4c5c88680a305b217bc7a841c38b3a163c31c899904ae443402281c28bab034c2ea89988bdf096447b45e9a026409410e8ec08aef41b410c90a885030a04069899885030a0406085768bcf0b8c20145e383b6223a2f0c1e110d113461e084d08bbb45e4a1f45db925e07c448045d5892e25fa140c5770d36079414045bb859a07c478f45af85ca0ec47be425784ae275c4828613131116a6209840f1df5160e0e988e28b0315442a988e88aef16742cb84f30cad14760e988e8891316742c78413081e4f7c244848b0a8e18da28cc1db03a6221a279c0d3008a266225ec90d0c1e24721b3c1d303c2213a022c367097a01143ce81d311890d9e1b3810103ca2562080c4032826442a022c72d0ad201140e981db020113468bc8944897b075446844b587da0aca1b3c36703a623421b3c01f06cd0ff673683fc892b3dfc04f9344883b045420e43678aca0d9a243c62b262d120631493168863152c1e09317220610c223ec3bf0c561c9221ac3bf25950b2e0f882cb204910c63158c28884318ac9a9441d881e10544e543fb878206ca1cbc3af26010e461f6938686cf14041aac3ed1acd0d2e1d092fe864b0e9c8a884fe85b344042378f5085630bdc150c3db06950a1e143884903c22292143c1db03ae21d213ac69b01490406443879d11d1034e06985ff0201034e069857d093a14f4008801f0af2157c13a809f013a33dc46881d10503100c4ac4275a2d2048206ec0dd1d36031478840dd81a202fc75440d38afa09d487c827501a616742c786350022007c04e810108aa0a0414d8289050e035e06b80d101ba3cea06bcee901ae3a6214dc0bf018a3a62144cea701a23c3a143c019003e02cc7bd80a48503267c4d2860f12fd034e0cd853f01a509d64cf8275134a1d0c4d54275934a16742c782790c6a15f42cb8657020217c44bf89ab08aa183c88a8f090c86037406289131a46433c7d683a1074e0a844ac93331255048644e81c711a1040691981210822103c22b8275133e04044ac849d0b3a163c31a8281135626941e683a103be07644bf889d10d2346c9b58837227a24aa140c49d134a0b7424983a105b20764069853f0502225c9a380a4820304849198411081e115c24e8275133e0a1c0cd853f01a6) (ReplayFast.packedGroup 6 0x1aee35d81e512a91aee4ca8675a46618d64cd86350536268231ac6750dc60a6c33a871b0e9a167c2c8819b077a446c31a86bb004e0794013894f0c1e3a0c39e91548d7701c49b586ba8e9b1d444aa471b85de19d633a83b1075e0a6c3a6859f0b2218dc0f481e70e3642723a6c74f00e2009a38dc61111f119d61ff86750eb20f6c1f083df07ba1c6c01381d30e9a239238dc6750b4616442cf83df0b320f7430483e107b61d6438d875d0e9b07a445f874d116d1d763ae80a90c863eba3aec1ed03ce01c419081c7039a223408988508e3707a44a688e5123e02a41018f8e8ceb0a6c2cf85990b2207a42d181ed03ce1d0c3a7802707fe0f6c1f083df07ba2534472875d0c1202a4038832104063e141af871b02262202300c55f111517a630089750e8a25c2109c1e903ce17a4109867490034a5c79b4739a5da4d8439c4347868e0d0c1cc41dd83ba06fa3ffc5fd27f51f8e30a87e28ffb12842be47fb85c2454a3edc3c11dad05be006800902cd03a6074833102de04fa109c2b704251a062a0868081e7159407947d7875e1452209c7490825186e0f6861a8963158c25847d387b61fb21c9c559195109661c3839281571d3c055424f84b2093a183c3a9060d1e4615f87908fa30afc72947cf879e38b23e5c8db23b915de1f18576821b0ee40864395875a4d7a1b5c36b23dd0e4e1ca83928f930f8415947b39c1a3c9204cc24101311e2e0f681e906991dae428876512291aee29f86bb185a212a35dc6bb23d2259a3b2d36b00e11d7648d89170e86247a3acc59f0b320f848f24757928e24ec3a8894a842707a40f385e9042608a4768474d8c86080c850473d8e7a1f1214dc74d05351cf64b5849b07d20fb439e474d8e5607944ca466b86ae0bc4a2c429b85362552156c1e903d60ab214dc72b003a0a6c335874d0e7f1cfc6a4474da07e0ed42a584211b1119ae395829b0e9a19ac01383dd07c20f142a581d311ca22dc46e85510c861d2424d82c92822205a3a6c29b0e56352414d873f83b6074c442473d92ea242c4b586b98aa20062354c6a90d7225aa354c7550e9225d233cc6790d52248a39dc1e903ce3c7c79782151e691cae8e180708e3723940e388ae85370674386829a8dc71af44aa42ad87d60ab2364c745145d1b1e0f681e70d870edc19046bd83b2226235dc1df03ca21ca1fdc19d07f5151e2a39416855b194415646b98e9a2762300c7530e9a27721fdc70f07da455219ac54b07f50cbe35c8335065e3fc219ac3350c0241b235cd0af0c023fd235bc1e903ce40dc8cb90b08d6b1d0c67f46b18a521d147ea4681893e354233acedf042e41b214dc3df076a4552038d23300e102ce350857c80e30a6c33a85910b4602cc34086dd00e2003c010812b0d62214c436887d0d8207a40f386b50a7645ec42386b701fe3ef410b8fc48d6b21dc43e859f0b2207a40f3863510be183c84c9065042e3c12038c00f002e01c2358c29b0d02003c010812b001e005c03886ab82fa060c0c28eae8d030a6c41a855f10ca0734466467b82fa060c0b98eaa86eb20cc41b87950ec64fa41ba83f88ceb0a6c43281df12a919ce2cf85990e7a19d439c42a1854219cc4d0429b853602cc355923325ea269c4d0874313350a864b8896b0e8625d214dd233053602cc33d8681269e1ac413c82a08d630ecc24446818b3e164431b81e71122229c358888903e241a233dc29b113202cc2cc85910b4614fc88d934f231e0ef495a82a10dba4a7437c8700854325540e889a105ae249c4cd83a1054223944c592c51a36450c33d42a187420f3498287c3105a1a0214dc1d9038e02cc14d88e10d5630b214dc3ad0346071c150829b12450a860e383ad034602cc2c8800f0b460a6c46092c5185a2f5433c91f10dba43744ad429b8afa02cc2cc859103d2168c0f384030d564bd46168579256a143c14d8d550e0e1c1422886dd0df2132c0c482a085370adc2f886a30536127469188c68d5715f405985910b4614143558649032a1154383467b926e19ec4a683c707f11ac6455861111110a6e46e81c7114d0a2614d82888d57003c01085390a7e04b2354c35d12411a1e29c92f48d03346c4bd42a183d207b4150467587d6196a339c7470ea22762059c53d03d2005c00e867307824c5c3068c2d25ea15e42be81b10a9a124c2418675016630a4a138cf7055e100c34088dd11ca22dc34f88c08d030f0429e801d185233dc20181d112a919d6007801d25de440c04f46738ce61a0433a81c510c919d63398847039a1a02339c6810cea4d6433946758a7a4ad461692f50ce91a0629e8c2d119919ee4ba8357129919e61ac8361127519d62cc800f002e00842d1816b0df2063ca0a812c8ce707440e388928cdf1584924466b83361c341e091548cd32334054890e8cb3186432c873f0a0a14448bf837f0c1519661bd838722fe142430546578936295a009c01300120272325c11b208d192641a86dc8c8f0fa482643558aca0d5231cc2bb2391138e1d9853f2542188488c4415a25a4ae420a44b18962055c2714621a336004466e461f8aba46ba266c4cd11ea132230ec53f2569186e2ef86bb044d185e2ae865c8c030cc4196907a865f3fd41978fec8bdf01bc0368024802301dc01c80108bc744b41bd81b08bc30eec36a93e08bb70efc42e829522fe188411345d78dde))))) (q (q (q (ReplayFast.packedGroup 6 0x1306206840b084f1ee40cc88ce8707219c277838313210e2e27789908707073c1c186b7119d0e0e38a873d023f158c67484a90a8a066c08f912b2232132c0d686d706f60e0c21384c1037e01ec0ad411f8ac612a4087811f0716340c0ad80250876163a1c5c563095215140cd81bd225a178c0ad838b24e91cf60f188c28bef18542fb473b83c62572395c1e70de24b7238dce0d22ed18b6172862c8d8f053435ec113031d1ade2b183668d5307944ae4479880e102c46188b311921d4c23c401d85b2007234bc115035e1cc4792837d011e38ec16c802506f6417c0dd467987d209540dd4673811e19a616c924a8c6b126c4ce45d58aca0d9e1d983df06cd16fe1e0854b0baa0cd40208389085a16fc3ed401d87be00748bd462183c6255a304c0e3132d18064c0831d10c117de203840b0a664bec3fc45ef919230c443045e983d2009421584ca8bbb1b2c10945db8a7630b22d4d1691c3e17722cbc53d0af1038e2cb80e303b2087c44d45978b2e233a2d2c2c5239111e63fc861510661f8423c40e381c615f2080c53b0c01038e2cb8493093a128c08080e3119e167629e8c2c81c7255c203840b134626a44be899d119e1d0c307834101c6226a080c4a30b2e255c08088ce8b2f16742cb8ce513511676919859d0b2e267429e81d112ae4d649ab893f0af224442ad86432246264a2cec597015224449ab81d112ad165e91989a303a209e42cb859d12fa12644ce459d8b4a25f22cbc59d269e165a2d2c7090332101c206840b0a661ee43ee847108e6183c041896d2546165a2d1c53b2321167e30789b48b3b15644d4459988c607a22cbc1c7113516463078ce08b1f158c96d458397e602a45b24581a1da3c0c11090968aef090417093ea851f0f3c10182c3051d06de2128541022a3f940109139095a12ac0db808f07e617dc22f451d8bfe127c22f45198782152c9c7412780725084093450387823ac2271c60d262d114e9b98eee882b3c2c87a8221213d103e1238080880b00fca0543fd877a06c21fdc2f1261900461c29158801f003c00843f3801e17ba1f3c00f0bb50dce007862086cf003c20a4341801e138a197c00f0b510c9e00785a48353003c0d4410d801e0432189c00f0b390556007815485b3003c2cb42ad801e163a150c00f0b050a6e0078404850f003c2c04281801e15da133c00f0a39097e007851884ab003c2814229801e0dca113c00f07e5084e00783fc83db003c1b341eb801e0d020adc00f02b507a600782d883cf003c14341c1801e0a020dbc00f04cd02ee007825e8147003c2074071801e089a012c00f0049008634085172799007628281be801f0a6c007401784aa08741148f6c801f1824201800f05ae2552007c60903d2079c35b81fd001e17fc2d1400f802e003c2b086ed0ce618240f481e703fa070434b857d0f89005e2cc8017230a003c30481e903ce1adc0fe8071003a00842f483e70e7e2552010c60903d2005c01081e70bfe0a842eb816b0eae0d744b084d71fd208547f6401d8c12003c0f6821319de3fc42cc8017230a01c40f481e703fa1adc00e85ff09ae0a8430481e903ce07f4109845308aa17fc2ae86730aea1bec29c9045135900763048017003a17a431a872b055a02ec0db8f90801f18240f481e70d6e07f400785ff0c6901c630481e903ce40a483882152149003e0f6800f0042157c0388835043e049a038c55f0c1201c40f481e703fa167c2c881eb0e364dac2bc857d0a76028c964911c83db005c01086a9065e1af431a85e907ce07b41bd82b302d618cc30481e903ce07f437d83270cf240941898fc683db0f9c30481e9002e00840f383fb02d607040f6867903fa1a5c4ca856f214d07b60f681e70641028e304859f0b22003c00e863d014619a4478873d1e751af6038832f0d5218240f48017004207b40f381fd06420c9c363837b07721bec1a686bd22da168c39d89090abe156c0b5473b8c12003c00e80a30cd21cea197c32f03ce07a430481fc865f18240f481e7065e3ed47df82151f8d0cbe354875903ce18247f48171204a0cbc193903306221d323acc6a90c120c4c197875582e206047f8431383ce0c9c3aa83130e9b01c43a6432f8c1207a437d8351065e215449d894b0e361d4c4a147558c1207a483c821521591d3649189350ea624c2354c6090d6d0f9e1f386a88e7f0d74750875312951cf64b88615129d1cae46088e10ea6236238dc07126d61af2377c23f272d168e2d1872b05411aa6377878a8b47167c2cc85910b461aa44b389d10e96373a31ac59f0b3216442d1863512ce27343a88dce8dc73b348459049042e3bf235dc215212d19d6876908b04324122334c8f11126022c4a7422b84564684811822520c118d631a896b0e9e25c231ac7530eaa27522f4c5e92789182630486e30cea1cfa304c6350d761b8c1718609116e074c0e6876a8c131c6c35d83b30c6a1b8c171929d117e080c33486bb0c6a168c2c8859f05c6166430481e903ce3db439e8f848e371aec1d986350dc6168c2c8859f05c6166430481e903ce074c0e680a9253a1c6c7b6820312861d9442a471b8c6a1aec2d185910b3e0b8c2cc86090e361cf60f4822f042a17fc7c4471b83d2079c7c2860304061a8c2be89428dc71aec31a82e307be067400b801d016a359c826851322aa0ecc4ca81db1131) (q (ReplayFast.packedGroup 6 0x19ce9a2914102264f6a00ecc6f003a32e22fbd22f104100760ed8ae103a600742fb45ef8bde0c022fbc485063a1e74a3c8b1d16162dac5bb83ab047e1d142fb91771efe020c59684ff10661e540f8825a8cdf16e465d401d803a2c7488d8b550f3a2ddc07192d916e5038e3a284970c1e1ae200ec4852236007418e879d0c5a11cc0718be91946326c6528c170877104c8ae84fe803b161c9a28113011a0072071c0d317de32ec65f83d70875001e00380e28cd315248bb873122f6023c08382d90cf118d610585950b121b749e3462184060a4c3e786410dbe068228ec51d16c109ae11c93d284cb099413583988c131b049cf46018c0202240438a908c032eac0428ad68bef2c745aa883b161517be2ca859b0bc7196c3a045d58e9e009a2dcc60f0c222eaa2c3c111012647b2242c48514a5154e0e88b60890b077c24240e381c6161a003c0e3000d121652984850aa515ae2b58cba8b6f2dcc3a18b7687070ec41c1459f99461d0c652455383ae2b821b6c52f0d821c821b4c6430c1e12641648c2b0d160db41b49130890b12142a9456b8e8632fa2a9c1cd16c114760548bee8283115c2f58140890b12141a08c6e81330b8404c44ef84aa416a19cc2f1067112162428cb889db125c6484155a2ee1fdc8f3808f02aa19e225dce31097650cc180448583c2294a23ccbb303e2307a239c7450e9e334a233c1d303c2282a21ec2f728bd10ee2a8874f268510e68459009209110b69a6810300c6456a213c1f106b2412220ec41d1f3e1f4a206c3e90c8e06fc205c14304a910269b3800f22d1101e2a58420816702cc2014397887a116a087c10f27990e2e16f8ec687070b94963433f8bd60cfa1b8c5f50381038e07181db0c110dbe36d8396867f461426e8061067d0bfe17f87d8856712bc2e986d503821bc438042ad829a19ba08fc14f0129038e071811f132d078e2ff8705055a46e20eac4250a39047e44d81d50566075423c811f03aa268c203836f26ce45a408381e3087610e404a81e70c6a16fc2b8910086df038c9b39169020e078c21d8439012a079c25242b38716219a0f1d317080e10248b484850ae243fa04ac08f012a00920eac11f1346075498a886683ab516c31041cf835e0dec9c3411f87060acc08f81cf03aa13bc27689bb0f9226ba0eac88310de1f242748870839f047c0e7888310b621bc2748871096a075442641cf89de1cea08fc5710e2a047c1d98407081215bc0e788830f9221c4a3c929d109a215c0b2813b1ffe400c2219004839f13b40e781e311ae1f2447341e38baa0dba08fc71506e213b40f181cf12c6047c461437183ca216a1b7c11f13890ace0f2852908161034384856b07060dbc41587b903320acc213831d1e4a0dc44a888c30e6219ca1b7c2b30ae214a41b7831d035e04541cd871d0d7e0794689895086e307944bb436f8566079421342b38ade15c42b585290e12101c206840b08ce17dc1b8860d0c1e17bc2f1836f0f721f7423980831e4a4d147d5859f0c0213a427f892d11de0acc1de912486df178c2b585710ade17bc29483710c1e18342fb846703321aa437e86b703321aa47d585710b6e00f4046842d0b720dbc33488d286df14a42b8836f0e3a1afc27484ff2706154a37ec8fd120e22cc274839111fd1aa68c7831d03ca23ca2f1c56b0ae215bc2948709080e103420585e3010611cc3ee86a90f711ade4dd88e709d213fc4e286c712711aa62038e488bc715ac2b8856f0bde14a41b8860f0bee3c949a2859f0c0213a427f892d0722178a300cf2511fa26d40e486a88bdf14a41b8860f0c1a17dc2338709080e1034205882b10661ee43f0847301063c949a2859f1c9216de7928fab0b6d167e4dd89390b3e241a2dbd345033214a42db85ef116622ec2cfc3bd2642167a2f7c4e907da4e1c49689bf04521b042e18e8a8b6f3c9447e88d3077a09fc92581ab0486044416c459f880e103436084ff106212fa2a9c92d0dda1bf2213c4270b3e0e442db85530f92230a2dbc3910ac214a43848407081a102c3e4895d12a2230c2a48f7f033224943dc86ed0d821f9425f80f70b6e44622cfc427131a25dc2c7c5490e6245dc8bd808f020e11c61f993710049109e213879d138a13a44dd4383870611c223cc99309d22642238c99308e211e427484ed0e8a1544294856f0b1e07942f7458f863a18042c7859f06e117be4ae8951231e17dc479458f863a18042fb92d911f911e62768866836f127c0db4471932613a427681e503a6163c23888c308f20c74426458fa2ee45244ae811510b511c64c984ed03ca219c04780950a920b64238842722f6041c1f9819288e306bc08a837b250a4f321b8c407081a102c23887e110660dc438f447991ae13a4469442792c613a44ae438387061d142a885290e1210342058479035e38dc1bd839b0d7e4e1c213871c88f30e0c3a28551132211e4618814d270e4e241bd83c507d21b1c2f78061016a01dc0d88507247a1b7c399883d105a163a2f7c7450aa2139436f8733107a20b427f81e51249130603b818d20be00c4012447982da1d14260811305f23dfc9a2808308f2063c0ca81510062009404681d3080e17bc45984970fc511e617c81d3268a020c7bf81130a5211e404683f30329109e213882a8bc7074c45d44c18e8a15442948709098220ac2c7c4ff1251) (ReplayFast.packedGroup 6 0x87611990b12116087477e423388a608cc76e4353a52a0d4a2bbc7c70aed1bde37b942a84ef0ec43ae82768efb3e5c77380bd1e711386283850509c11dd611190728487090c0404037806e00cc2654211842213823b5c0a917e91d965b480a917ed1d761c384008d771aec3834759832a0e2422d46bb88ae1aec22e42178eb23bcc10b90828eb308b476a47578eae1d643ae82151da612dc76d475d9d9612dc7614759845a088481084b720291d5e81c8757042e3bc23abd089096e41fa35dc0371f6d19d633a85818d76088c117902284d716041358efd044a422a3a9c04b0ea608bc10a90928ea7438c10c908282ff3acc0bf8efc8d771aec830474f930a061c0c08eac82ff05fc7ec474d944202a4503428d8d660a32095cd41016204aa13ec27d0b8209da39fc025053602022ccc2430b311cf62548f728d531aa45a2473b8db217ec38346eb82c246fa373c3cd078e2d0235cc2dd058a2fca35bc49b0d711aa60548bde8d1f1dd40c8467382a2051c339468185ba0b145904673853645a2337c507222502ee23180ba84d709ac2c046698936125c64a43d3879a0f5c1e946598bf217f4038464d9ffa05d477e462f874e1c722dbc1510b6d0a6e046829a8c130e9c973460582a2138402d818c8c0331a463184ff180d158e1c392b904ad055e2b183e9225a06fc0ab8254846f20b427f8c6c82b7056c11b85b88bcf080c9f745b983b610260e98a74846f102441482368b6f051c012440982b608dc20492d903a61f2498485a98b522e043a78b828b531d143a48b7e8877051c083818e881308dc0ad81e103a610ec20489fd2236074c0f08a050ad21f248bc8a131422038c96c91f688130474204457784ae0e6221dc1d303c2056c5038237261208dc96c831d0f92074c88d815b0aee2d6c58b8b5916ba2ca421d8b528aef056c11b87c925b2074c5b381d316322d940718b688813044c17c9345011a00940a8818e846f074c0f28b4502b706742b1815d046e0ef488d857707d2090489681bf015a10240ad8093023a06ac1fe803f0a1609dc13f839905c24abc8e045778aee0f7c11b83bd07fd167e2098a568b330234040850907f915de90082370962159e373868b0d8e4e240a681cf077a158c8a2819328d6041c012807722d20ff428384e1089a1c1c8c186dd0b7a47ca258c68b2712053427284b1247a0184283802500ee0ff211bc23707d24e1c0ed855383c227ba11bc237098f076c210c1e5159908de0ae8c31046e0f7c3e4934d03b607844f489e513f2080c8e589f50c861d2432e90a080f700742a584bd0842207c9a9938126ce041c18e84c703361c34201879d0d9612cc2a984310d4201ec2be85668aa7007425e8467880633dc6434421803a152c25e8467207e10841804467803a152c25e881f098e516c8bc9353287e154c70f84830afa119c0134553897a4c2400e451d802a002409541a1844e19340d044ed806621e214ac54b0529131ea3c84bd897a154c63743978bf20e5a25ec6a90b3a007223ec3bf0c5615dc23e43358ca219649bc8505098e1bac372833503821812010cdf90d0200847a48598866b089c80d4301a70a16a214dc09300490a5614a83eb0782066c386917905364e0498b86cb0da2030c13384bd234a03b41808e1f06690a6e1e093810c5e0a6c36584ec852b0a541f3885d09db099c375901a88e71b94133410f895a043a205ccdd0816466a00ec01d26a211ca242c7ff044d11ce00e82d718dd07761f48241077a1a2c069867904aa0b64972912c81a7050c08381dc803b32f4239851d0bce007413c80d288f316347bb442980ae05aa0d1c01323ad034e21484730a3a0f7406981a3003a20a499980a10c0218ec23c866f1eae071c2db44799052157441a84ec8853147423985e7090a11cc00e851d01a6466c0a18cdd015a157c1d68537034630b421487d7106a20a429d860107e6065407b81a70efa20dc23c8ca3186a33349598bc488f30eb42dc8ce108f2167a28ec0d30a3a15ae0e38b608a3b00742ed80d30346007424284730afa100c2b582e50d361a8435180a10c0213ec38387050d66182405b851d1e1e071c5ba46098abe4b143eb86f90b1219222b5c473003a15f424980d3221615ac33986090e8619a2339c1c716e519a61d68609038e2c749838b548c13071c5bb456ba2160f842ae87ab07fe20d41d884ed838e2d545b58b2d25662c2a23cc7430d6e4e9a069c47301a60f7498f8ae081a7007423984790bb614ec2be840325ea128426280b70a3a034c7d784ed15ee1d0c57a44ed89420ecc88d848888f30074239847909da100c2be80b70a3a1824919856a8c1313147d7923301a513b62af834107be2a8c56b83ff106a4ccc1d88aeb156e18245484479a69e2b82214c3eb22da4dbc32982270bfa0c9c19f842900de116a239cc6f03b231bc00e8ae1043e154a00eccb903b62b8439d86a907e2074c00e8485076611cc23c931d063a2dac5b9882909362c2c055861110661e543af868f09da45dc7bf808301822cb2276cb73161618445aa863b01121f8c9d180c1097208bc59681131fad11ce05c847288f31aa41f8801d07664c7424286a907e2007433483b307ba20a4252867309da25a423c804a8e771aa40ed879d15c11bf633c850f020e453a35bcc370d82333a354ccb903ca31ba345c3bd1145))) (q (q (ReplayFast.packedGroup 6 0x13a460e486b83b62aba434c28f0f4207943ce8c08905f1e8442b828f1c1220bc8da8631045217ec0fc8674851f219c3d0828f1446138e0ed8ab2851f219c2b683df0f424c7c14784bb83b62a1455d883b15610a3e42b886707be14541be8e61085a1e8414785050a22138c2ff8674851f215c43383df0a2a0df4730931f186215b400e87a1225a029c0ed8a85157a2ab411f8a2f22660a3a122c56507da1c3c0ce8d45048a12ea433c7a110cb079460448578f4207943a9947918111476907851d2415215624d8c22900f497c8ad475383c2201a2b9c5730ea5211e6138745184909ae37192a504d520e6101866a8f53076c56f459b857e166a3d0c7a103ca076c3eb87a88feb45047bf8113268a024c28293d71a0d1ea656681130c9e14141dc80931c4e0e149ea47a183ca1f5c8ff471788262b92125c3c30495178e0f08a2c8b37154432186132681165624d8ae4896700c442c43558c62481a03fd24b028646d41c885650e1e06742a4869706aa01fc29084b30b1a16542cd86e50452178a374ca99145e2a1a0c5c6e910f5024e08993450c9e024c046850505b206f49fb818a8bd3076c573430d9f9e0c34188902f26f6432a125c19d0e1e0fb40528633236a092c925425185e20e8c3e182510f4a0c5a2c8c5410bd1094638487c10f861ed4416825084bb4e7412e44e3a46e138a19bd2610b12459a184c7171f190c1609d83370ca9093e11f86110e120c24182824f0b210c26384933106124bc412e40f586fa03d219ed4291989092e125833c8d2b1a5405247378e6e1e84117821521291e8682e822320391cde87590410432421a116c7370f4208b41178f008f433bdc11890ea8e6f410482e82391d911c860f88b0c8d8b136c6e286dc8d132c340f88b2e8c7b16f49be863c8d0f05bc91a406380c6064a342d2cd0fe90bf617e810b25d519ae83e936121a518e61da86c50daa211a2c8c2bf266d1566600820318bd133625484cc89c721fc995848e891b064c26e87028917122c246842b08c6009220bc6cb23590e7e1cf8416857719ac11f82bb0f521e5427182608a6b0f9473043cd879a1e82163c643058e434227cc36106490d761ae8b3a87ef14cc97e43f587ee0fd4855411785ee4f72084c109022e0092180ca5510ca48cc52384f919ba029c18083410a6a4b5c52c8a570c1e094c3a18689144114d61a092d7264612d495a87d713f229a45358a5f0a4628cc043860f0e4113e61d6861d060348cc18043ad93de071c5034301948e295c29a83010c7213e42ac860f0e8620d42c8855f10520eb22accbd50ab113e6180801d0a6a18e495183b30682020c52c860f0e864a740b284f90d0918e64308bd50d0e219a29aca57060218e429a834107be2964307874322ea164229ac301003a18e42aa87370ab2183c3a185911052126429a8019038e279239bc301003a18e42aa83b3253a059452c860f0e86126400c86859442281c51c8829027618ec8054639860220e41a087d714b214cc307863914be27e439b8a328c73157c1ef92b923360d0427d91b704f6508c31c88292826099c31d88571e7617f47ab86851ea520e6430886710d215643d5860f13de14b40e389ff0e6f021c390c6c10e4220e418746899052164631d80a110ae3d5a2acca11038e27da180c59d0ab228140e389ed28b64aec9c8859d140a292c5278029076a1b54180929d287e483c67b8829146e350450f813b01520b247b34559a8b61674014935b0b22219c8d886d50252321c41488690ab2126432e8855080614f41f38c7f0b3a46c49ad8867056e09bc63f860d076a15f42fc83ff0e0a0f1436f85ed0e6e355442084510ebe1a244358223045e407a435c7bf0972436a434ca09038e27c2433c9f9038e284a2c8d309060115662aa8a52875b281c42a8559269620f441683ad0b2121965208a5523ea087c91146398abe492c1f685d7096a480a27cc49909f1105e98d84170c71218e299860f04a602fc23b4861a69e296a42fc37f048e362229ac9e10a6a27f227cc01909f211da42dc9eb148603fc51548578112021c4f148558c862882429ca5914821d4452b43358a660cd2428c137026a2cda060c611015648bc060484f810a2e422c9c5d30daa0eec8b585930d8921361d7929c90970ae49cd484987761b542e982f72749211e2c985d2906f15941f68e0123690c562808d60859f0ddc18a40c1859e0302419d121145e2b0a418ca2f1881208e0f0921903ca076c520947913dd20860ed89ee903b0784503481b859e07c4817481783e25182409cb0f0c2a2dfa408c089150d20360e981e1140920262b491f6875b295c52c89ef075a05e2403c1db13cd1f960e989fa8fc7074c50947e18c262bfa3eec61519b51f6e0548b668fb3372ca2d8e968ebb02246e6473f8c1e184c5884593870a4e92108c21109bd10660438089151905e63a1817886d3095c39f42538e860da200bc01704a50cd63a88418846708cc3ae4295866a0a520d0c59303411bbe15f86ee8d6f1d2435b46e787961b9a23ed16b08f9175633185d485ff1ba417f424f8e12093a1bac39f06e9106e1e483cd07962c9220cc60f2895001e20d8419000d16464f28a270b2228923e3c0fb18151f1651c8357145918e61cf86388f172f343078bce8ebb2e6c15e82d517c5114e3218c7284670b7416282d1170d) (ReplayFast.packedGroup 6 0x52c085400b83b606c4312800b153e00ec1ef935515d228bc41e8841105a1e7c05681190d7e025a08cc1190a5618bc54b41198d622b9a056c0a70879025e896800d8a1e003201dc32b012e2b32005c1b10656134c0d4810b02320fa40d8800b0352042c0a18255225a143c9aa86250656134c01d800d015a14ac54b86bf0c1220f2085c6790216063a08cc3e902860e0412a912d0a1e4f3201dc1b103520fa4312809f0326050c12a912d0a1e00349bd8426801b1094866400b83620cac04f818d0da60f0c005800d0cf2042c25693cc801b0fa40ce814305b209547f585a88017027c0d886d307861b5c36683e9033a002c0068009023210ac2c88feb267e143c92d8399225a18dc1528fe7007600c432c822a831b06c419584d30bee06341228679021612b4829424587d2050c1c0825520a6143c896418d836217dc122867902160632122c1b10bee0fa4195814902860b6412a8247048917de08c842b099d17a6419882a8aa30d645e444ef873a17da0d8c5e909de17a40d883910c7d01fe07a807e836317a40d884efa8f2079463643d381ea0fa40ce870d26ce152c14383c1020e362412383991fd64e020d8c5e90cb606c427786cf09d201ec2f49389270e0dec6c1850702ba30c41e980190aa248f436f8733107a20b427f81e518e91b3e2f481b10a064e2431f46bda24228bc62a46398cbe052c31c850502221dcc0d644ef8bd2081c31f40f58e6203d40a184ef05b103d61f48679037e041c069850f01e9196e2f481b103ca196c6189389040e31ac5d28be50a0620ec646465b8c7e17a20d8c5e90a9218fc9c49387040e50cc1bd81b128d6025231fc4e900f518e632f814b0df917a63d481db03ca17a45664625813e2aca2fbc3570799092e04f824a8bd30f7c61884e926aa00722b7c56d003912be0f28aae85a70f3c169443d95ca1bbc5464097873a2f74574809707724dd442243b98e2e2a7a04bc2c1012d0aa617883590f79084e0f081d31411027e21e809f240102b63748a90813f17a404f8f7f268a4504282830300320fa4056912c813f17a47bf8303013e0aa49a293e31c3e044c08b84d30bed027e2f48f7f268a4504282850702260ee42f781950062491c04f8247031e161c25782130bd215bc7bf9369087a074c2b4863b094a44340f28b4d160a18445a545f782d6063a109d3d510020e1410945e99bea10f4181862500320fa49c384bd09d21ea221ec43d104516e60f08a00887b0ebc18185e90b720f7c00c9387223e4c7421e87ab1bea17dc08991411efe47b42828d07015b491c05645f78e2a00742fb863903b62b9231cc715003a02ac415912109d2076c5798a2f158917de27481db151d16e614785b88bd30a3c2fb856d0bd117de0e98639097517b60ed8a96856b134c2f64213856a1cec10945ef82260ee40cd82f707c6158c98045ed822647b47bf93e31c3e045c0b586bc86e31e2c5d842fb87761b5439385070e4a1bfc17d83708a5714a42958a968bcb1d746ae8b06855f49441574587a68a3dfc70f93e302d5091617793b8815f1b3c2c340ad815a02bc12245a9a25a091c8fd459b810e213a2c6d29723a217b4272410d8a9218fc08645878db2099c0524573a51e33522b1d25b0501138e154801903a6078466c8ce909d2282223bc58d0b121be21dfc52915cd0aa6154801903a62d82159d20920f90aa6154829300320efc23b81d30f560a4c00c815b0566166c25d85a90e8a076c2b9447783a6056c23b87c9221e138c3a485a889c7076c2b1447782b6208c2939369268a161c04187c909c62dfc5c1873f08ed16a60ed8a808b37056c14788228b0f4da43ce85a88ae729b441d8a7e8ac729b45408a7d07ae166a271c83b161e038c58943bf83a60efa26dc2bd24590efe1548019077e056c26d81db051e29ca26dcf7f08c912ee0ed8a7e88cb076c53a4337866e2da21dfc01910390afe11f82bf0bee02aa19bc64316c90b4e11f82b9264d0ac603b80248553079400c81d316890a4e00c81d316310a3e1d78113263e47b41c290f083874504285811303360ebc1ed82f7038609949444245821206520d2d16b109104be0d282b0812f2a0c1698aa68033219c3eb8bd1025e1e840f28019012e0aa4a0d863303ca15a460791b30dca175460883bf0489025e04b941b066d025e2d78c08803304bc42b87a103ca006404b8c0907623824925814307da159495c91b50e1e067441b8631073215dc2f74097803204bc0e488668123067434583bd01a6197c95c93b50ac615dc0d583990e8247042c6822909b500663d08c27025e056c42b81e50f420aa4604856d003a153c14788551846006430682930122076c55d80e3156102461ef8de52872025c04882d90827201c0c9429389d2076c55a428f90ae04bc0f287a1055230241d8856922360a3c053865d094a3df415b8c2710aa308c321841321ce21043cf875f0526088c34642a9825e1e840f292d918110a3e2c3859905b2456a097c7a1051e0aa409784e2866f303c3a48c12825f07942b48a23181e1d242ea8c13025e3042154c28f10ae1e840f28c09066e46d43188e09236a02941548229080617ec13a81f90ae50cde14781e50f4230242b68846851f0a3c42b81e50f4220bc434886b0ada30c400e856507da46bc05285e51c1a359c32d833708ca21b4a1c84ba90db)) (q (ReplayFast.packedGroup 6 0xe760f285710122023c1df839d0786002c0f08a2a8787024400c81dd0bc50e76048808f07390efe0ed84ae873b07940e98b26812307940ed808f01222b321cdc2d105ba2c3a1bcc1af139102460f2808f0122056c2b8800b23fd02460478379012247fa1bcc08f097a15c44e4800b231e06ee27481ba81230fb42b283030e1e15c400581dd01210ab62b8800b13f507262b8882302b6002a0d4c3cb0351023e0e48829055a15c4005809f011e51e43a942ad811e078414ac5710016027c11ec1d313fd023e047823d0391023e0e48571011e20a4005829519b1023e0f083030392023c2b885691052002c4048cd9055a195c1d98969067e03040f88083009645dc252433f8ae2002c3f241c983c24b840e494790ae2002c41043398ae2002c15681d313f6283c15f883b010645dc40642ad83a628420e4c08f07c207241d98a30839315c40058cd6811f072404781e106f20ecc19c833f28f225a405b85710e9a3e040e982ac87031f6c5fa437986f20ce418a43798672336219fc5710392027a19cc5710392002a165d2d9051d023e04783e10ca20b8c98582cb2639043e09d86208037006c21840bb811216ea04ac5ff093e0754212810f08ae016c04a91bb0176501219ac20306b23cc20d9d237255606ca197cced229636d200dc01b09a10c5e0f6870481a706741de92b90d16034c2bb425f8ca6097c2428700860b015c0b142bba7021afc15d424b8b36092a17ec35906710b6691b92ab03590b56178823f03e2080c1ac8db906f1042e1d1810a855b0ab40f889fa859f216c3e380f901fa2b3a165c37f1b810aee1ce916926ce020c07b82ba858f120463a42c1813e28b215cc3c909f10ab601e801913fd089e3058226854b2c845918335162d0a4e2298c7684cf114c5ef4265873a0b0440a41e385e20d640f142538c1e0d5c97e42478c860916178855083c70f4418241a18a82122a086c74b058d03963a18862817314bc1fd40ab99d20432000c00104c9023e2c481a081170a4c5e9403d8606138a005c1d3001500961f991350049002e00580e5007a0c74232403d83a602ac01e800b03a62d7a01ec03d0116039404f8495273217fc14685c5011e0ecc3ce80b9253a11dc1a98674811f00f407293990116027c2ff828d0b7a162c2c486bf092a1b7c292800b03c60eac38e882b224213a400e87c9011e02840ed824514762ba2122cd5d254e29ca0f1c08b0016091a047c7c90bfe127c0f186a505c6198201ec1d300162d94045824501ca00f424d83b3013e15a44b484e9003a10ec40b873122ee023c238424583a6002c232408b81ca0914045822ba62e40fc24a85ff03ce100c2f586a10d75022e12280e5207e02841da800b013e08ac94e946303e2412479683590496022c427424b90222b02123c1d30975091664380e48457074c0ed8a6e84534aac8a58194840329e42748a7683d30d6462941bb83a62d1a085c23f0572042a0a2c3a303e205120d8c2cf04b506a61e48b22831b1844657414586b20c5a0a1c47f099503960e981e501c9046619b8b1882170bc41ac87b681e3051417e40e580162d12055c00b1611025e1b082ca807b002c04f8b2a8017002c0d880e5001600f48da80ab0c6200649258097036230c4704809f0ad21294334831d01423d443ff90e901a2080477f804b07023de2055c00b047a00f600583ed0aca06c401e87b3098d00f600581b1015604541938f25007a03c2055c0ab021503c607884ce8217092c00540ab8362002c1f692bd06fa029420b87ff04cd025e00580ab03620674387856507da4ae49258143012e12ac28b823d0ffe07ac7069438815706c4005856507da042c15680aa82173c9407a8e0c81e3097c05240e58ffe08a2055c10b0016039404f80ab0786492c1f6870f033a03c4702410b8016039419f80ab0aca4de404f83c300160fb42b2870f0362492c0ce8149028603c404b925b0732145c12381e905b210ac26786fb279250e4018845a81cb18cc00540ab80160cbc0d840978a82148423185908017002c04b8c310add025e0d8800b097a073c263400b8016025c04f81b1063a219408a945103ca31047928115035e0dec1be8e3b015602b609882a8815713040dd4097801606c418e81e518ed00de1be8e608017076c01b80ab00162a2c54c8527012e06c4a2d80ad152d025e0f28a88806f076c0d880ab0016027c21083df28b6100c3ec803705c6145400c837d1cc210b404b80ad87be100c171851506fa39841cd93990d7e17a438e40ab8362002c2698425093e17fc0a08494812f2b242f38aa8806f2af41ef840305c61454555837d03e239845658359040610e2005c1b10ad2002c01b9315063a18ec2528097015607945d040ab8c76025c0558497221a079430a8c88815707946334097893644340f280971732183c5d1409789364434309849b221a07943088c68806f076c572800b098e0f7c9aa81b115d219a40558ac30296197c9c581930a1e14140538069006e025c54585ed04a62a0a04bc2d5012e1d9c072841915a502ae5748625145e20f441680971516507c2f64097905a02ac5734037832600dc085400b83621a5c005403b8bd64952005c1db08420f7c9aa81b10016027c0d4803b1586052c32f938b0216144442c94390c1a2ba41df8a8d07462b9c38f882b22420ee201dc019155a) (ReplayFast.packedGroup 6 0xcdc1228b3c82ab4a8c04692bb020e4d3c1d98007080609b494e83f303264cb45b480e38e861b8a048c00d015a001c1d38b4b269e2d3c2aa80e302f22d0a006c0ad000e1c240cc80a907aa00341d9831d25464d3c041840304360adc30b929d016e05540488c5305e219543c09445176d02460ad8cb70d8214bc0488bba82b7190c3a18fae82ab0ecc94e92bb020e03dc951934f063a0f540548557223602341f98193026206e43c08787105a210c0aa8c5319660bc43d283a70d820d6418c41558d6a32dc1d386c109fe0db49d3866726763132048c23f275500360568007269e0034175823301520242006cc732236463c2ab830318ee1c5407286b50e8645743004007801a48cc003408f8016330a003c0070033002c3e6400d811e2fd4003808f035200642aa81d116fe190c3a5800d0e690066003808f0032002c0e88b7a811f001c1f883c1011e04e4950934f17ee074459086810e96086c98b8617289e0464868413980162fc2047c3c10a96001c1f880ad25420744047872d0aaa0b1498b860d289e043410d8617016e0cdc2c18f98821b1a7c08684930c2e15ea047c007015a07441e092a107e20b1498b934f289e086c30b80b70eca04647cc4007800e04e40aa8bf5011e001c09c815516ce0ecc94e83d70e1606643b592d918aa0bc432a94471771055618e822a8273001c2338bf5011e001c23383b302722dfc321929d048a2cfa09cc08f000e119c1d980a9253a03b48918c5481db190c6634007811e001c16380e3a23608cc17580798e5a02dc32e82670d523e62003c08f01c631d439683030a960f0498a916926ce001c9778d8900f201ce98b8619270216f41e0870d0336079c36585f5062e0302003c00b26ce03dc8b480830a9615543858965169231945f08c7b03320f6405484a70a5a4e0498b8431086a1afc3068073173e0e8c15e823f2222098417a82f30f1e1e4c3bf87990f721f9c0dc84db08c212fc09c8645000d038e04780ad18ea45a49b38107262e09a4a27938127220f04386872d0606066c10d86cb0c2e030405b86a9004a023411982671f3103068e083ee812302dc32e82931f31023e0478091011e0ecc94e819b0e1a4e0498b916926ce03b4134839907c2119c059809e815b002c013409f80162df4600855918be02a40f140918f3a332a047cc77269e00f60058c7080334d3c665400b83ca002a006c8450ec60992005c1db0016154c0058201001a0f2c1d9931d03c215c401e911b013e28b401e917701060ecc3fb911b00321c54156801d0ae213a40478091015a05548f38679026203041548c52815b030452e409187661fdc88d8571143205548f38a15015a19e2047c08f14d2030450e403d8ae200f4160838b145900f600c8569094a195c38a82ad003a0ecc94f83dd03360c0c274882912d2012c528854506ce217c6c48d830a26456c1cc88db0686085a00cc1e100320a541c5823c8033202438a81c9003a13a410988ed01060304414833e801b002c10083cb03c2006490b800d007a02540f9400d8032003451081c90e2a00741d9857109d202442a288ed0c5a4c946c187cb22b50246524883b0c5a2862006c00d243a072438a801d0ae2074c0b382e507060b3c2dc401983c2024400c83a707be00f4071911b22ee15240f9871b0106143c0ad8a210a5215c42cf883d105a1c7435f93ba82b7023c5148a69057e2872071c1bb1442295c0728a46812307844048715243a0ce488d880d01ca003604787e2801715c4005839d10520e742b8800b0402038c96c85950812006404883c3074e15c400583df0e2a056c00e852904aa05ec5538aa115361b241788359107a1ef441681310e3a346c0df86bf001a2a720bdc09104aa102400c83c30ae2002c38a815b003a091c0bd8c530d921b8441f87af05f905ee2b8800b081210b4294871502b6007400c854f01220e9c18183df0762039432182c90d6a1adc41e88410c1a20b43af871d0d1a1afc2f88f7d0e0609140ce8ac11bca15042128d1302f6123c99a8270848f2bbc1238ac484ab10241dc8571001614d41c6865f0a0a143c9c594330c62052c00c83a706060ec4294883d105a1c7438f86bf0c1a063c0c9812d100e132420f827e81c70e742b882010e2a002c0ad801d231e446c07183bf003213a41948c8f0ae21c54005815b003a4b642b88255107a20b4a0f8cb284ab095465986c901ca2f62194c3bf0296197c2828413103d038e1ce8329073a08040e985710016446c8c7871502b6007407184e916a5038e0e985710016463c04783c316e22c6c07192d916dd0f0e2b887150016056c274801c873b080456685710016463c38a815b07860072100c20115ce0e740f08a58873b15c4005918f02b601ec2748cb4840307841e5839d13de15b40e985710016056ca2d8200873b0f2c1ce856d24310f2e56681e1148215c4005918f02b601ec1e1c4e918d90efe2b881dd00150e762b8930900150de61688bcc82ab0ecc0aa43298ae220a400542cf85861b8441c42ad9862208a12ac08f196d07ce1ef8549076645dc8bd87f70a3906ee0478a5a82cf15c40f08a0510760ab2057c2cf15990246574808f81221c3c2b8839d013e023c0ce856507da006492591b50fe6067c194825502b6059c05781f2811f0e7404781e50ad20ccc2b8809f02b612f41db83790375)))) (q (q (q (ReplayFast.packedGroup 6 0x560398279002900960e88b82802b01cc10d85110afa001c1f192c5269e14fc00a885f012618ec16c82ef013240f49508111020e0df40128081014e020c04583f5012e0dc40e8874b161d022e177808b06c242c2045c1d10735020e177863b00f2020c045874318ce02ec5d0408b99162e94635860f1035020e63b80830dbe0d3c098808a8107020c63b409987c64f8c8eb93e5055645848af828d0dba115438083490325024e00383e3054e0bbc28c408380f22d1451d8083107901e631d8c89174601e440d408b98ea2d141c98781010720b430084ff0ff22e7203ccc891746184c634401581461dec345808d002a0092039c00b184201cc997800680e7002c0038073007a01e43a381d1198a002c013850116c501e6005808b007a01cc1d38007012601e407a80991b6e02cc59d8b0d06ae0b441928083079a2db435f8b7d022a414c28793788167074401e4079801602cc0e880c100f2312c6558bad05a213ba03cc00b00f22e4c5e582d709dd0306280800c8167002c1d381dd1be207445be8b3b16ae14cc0d4918f2885024e0058007012603d46db80b303a20e6c59d8b0d06ae0c940418b6d0d7e045468940b3a236024e0058007012607740598c9300f3002ca1680788167002c38a93cf074e2f1c5c98bad05ba0d5c1e383f68127002c1d38db703a22de459d8b5705ba0392045c0070c7203c2041c3a707f20d2c27e825080f30b4430a808906ea1fe2039c00b1986002c01e800700e601e41e980ad09024e0498b86bf0c1a07445868b3b16ae2be4390808903de051203cc00b000e11f401340738016001c1438a4c800f001c041936b17a20166041936b000e4d3c02c8079068215f420184c5016e01cc9198b2b0152056c6114079810614fc616808326d6001c03c81d1165501e69b58c0880e7020c9a7936b000e309a02cc08326d6001c02c8c250a7e4d4c059846680b3020c9b5800700b21674612405981064d3c29f936b000e01cc1de877b00b2446404983bd0a7e066c386885d262e09a4060407381161554041936b000e024c9a7853f26d64d9c8b493170c1a09a4039823305d601e408681d11661016629f936b0146053c0c9805906a21bcc1f3809396660744608408b81064d3c9b58007166a074460940838016001c069808b26d23dfc8a08bff17d614142918083163e197c3fa8093218a2f6c5f08b8518021b846bb83a10c2a15543a381050e65020e0058ce917f645042918f7f17d64d14041936917fe07445f0879d059630045fe85d50c1e126408b8bdb145e20f43ef882d08ea12dc38c40d3800e05e4069811f0fea038a08fc79d023e0b2c056411f801630145978c3b0152195489187850c861e7c61c92d905a62e2a069c17901e205ec7bf9345012645042828523218a067401e80d30d7e451c67d40d387420b140698747023e06a694c871c833b002c9b48cc282f7001c0714179a64a05e208bc1c3022d05e600380f10cbe14148a080e281e3002c52640e38016308204fcbbf0c22183c5d4407fa22e06fc01bc37b1b05001e003821f00162fc4005803701e20b1404f807f0e8e038a03fc00b00fe3312069c00b19564e7c5e54037801601fc07882c5013e001c01b86971cba002c15c8cb0806f001c069865f0a0a4e2c1f280371b05034e32f8505271650cc0a583fd28d20a6a03fc00b01e2027c00383030e1e01fc704924b236a15941f680a50262029c70686410c663c9436f80d31962002c16283c90d82059c11f8ceb09b61a14625416780162ed208fc00b189620ec5c940f18016001ca3c8c7081cb14cc129409f800e087c0058bf1000e087c0058007013e330c003854b078202b424084871b064e2c0058487176a0aec62840e389de314204fc00b198615b401e4007800e48cc04f800d80162d8a003c09f001a0fc40038715060603c408a811f269e40f48c7841b02aa020c64182eb01ca2c945908b0109de184458a80e3032a0a9431d8031061a0dd2072d34f02aa463c0728b81161e13bc41d8b3d01c62d62072d34f02aa463c1d38b6909de469c41e88450ec616943e880e501c62c0a08fc00b022a0fc41d38de9163e2de41628751231e3c9458682eb010608fc30893c1073e0c446c3824e81e3027c006800701e24d3c0aa811f163105563a887471701047e0068007013e03c49a7811f04c903960aa80e516b220ec58740e5a34e039441e87d1160d0556589883b16b9047e3e087c3224220b427f8b71234e2dba078c00b1bd22db458f8b790d8214bc162875106c20d2a071c11501c640f204fc1d1001902461928b70801b0244919800c8123002c0068007074e1c54181803d07660c7496c8403263e1e7494e82b7078a25a404f863501222c7c5b68b0d16761c8436083591b7e0b52048c00b01e21b045fd8c5901520242078c0f100162f6c5c2813b05e21b841ac81450f460cea078c00b0152024462840e381e2047c0c7409187aa06641d3870902760bc4370865522461e043c287830eb61e7c3d7828b0f9d003600680ad012231740038bf32546023495d8107269e0ecc201826d253a0fcc0c9932d01c62fda048cbdf001b02b4003800d01220c740aa8167161e2dbc15e823f0d8233ac13c8b5882cf05549a783b3000e086c1ff854d0c2e0f1419b8b690d6a1d0c41e90f71d121e445844155a69e0ecc0aa8b81253a) (ReplayFast.packedGroup 6 0x158c191425585320d1a129c2e3015909460d781c70221093e04581c7001906c63bc87770f2a1e9c0d84247a53a0df429a4241800e187400e423d9e2e06047a341598b1205620c6c371047a184c0c6423d8fba32b211bca8b0c222b72119c73f160e18445ad422b90262d62113ca950fc22b6a10ec135026e2cf210bc007042715e42ad807a841706040f74201a2e6209a005c00b0601036e00580da83f7002c62d41f380164e4a0f7c00b245507960058a0c83c7002c50d41e180162c7a0eec00b15f5076e0058c9283a7002c27841cf801613d20e4c00b09ed070e0058ac6837f002c62c41bb801631ea0dcc00b14f506be0058b568357002c59d41a980162cba0cfc00b148906760058b8a8337002c606417b801628fa0bcc00b14cd056e00589f282ab002c532414f80162e4a0a2c00b1619050e0058bac8263002c5cf411f80162ef208ec00b1525045e0058ad0822b002c57e411180162b62087c00b157104360058aec820f002c55241058016295207ac00b16f5034e0058bca818701546d240a580ee34e2043c7110e2601c200bc5d70bf217f4060820b0bfe030c04391c3017614f49ad87f105de07ec22a80a50d5202dc00b40a58c66029437d88fb0e45021e06185d70bf217f4060820b21f217fc04380d30c660fb405286fb0faa442c1768bdf01ea319c63482c9040635ec15940f598e631d4164860f040641da069c5fd0182034c58c80d30bfa03042ae821b01cb071c54f40d3810e030c2eb85f90bfa030410590f90bfe034c07280a9016e0b0c1018f8305da4b8417440e581822d2c5bf84fb0c3e080c3ea86fb016e160c7c783091f15034e04380c30bae17e42fe80c1041643e42ff82c901a6039427d87d507c202dc07a917505d103d610182c91f0641dc3ed860f16a1039605b82ed0d52371a069c0870bae17e42fe80c1041617fc05482c9016e034c3e4801d0caa1e143c1879f0f5e043a069c0a905920bb46e34087a69e17f42ff80d30182175c0438bd681a7175c6294087818643e42ff85fd010e175c56181c71671021e16480c10bae15741f680a50faa442c1768c45157e383461f860f010e3cea061c5d70186034c3a88ce518aa03942ff85fd01821ae41f882ed0bae17e41058ddc81cb030c06987510bfa03040ec8ce5269e2aa2069c5ff0bfa03045f985ff0bfa030435c83f105da175c2fc820b0bae377462940c38bae17e42fe80c1041617fc1f882ed0afa115410e40c1816602e205dc53d07cd02e61f5916c816711cc9b740a3801630ca04bc00b17261b845e1409380163302045c00b15c5018603091da80e749bc2258fc0806f001c03d861d001600646384027800e01ec9c48037270d0066003807b0c3a002c003807b00320e443e64019802a001c03d8019040e022c0e7815d004e024c039808e804f0054003807b004e4e2400c40278016140c24080268127002c19e4091801633445cf408b801636ca041c00b0d1101e600594548047002c1668b9e802b001c03d861d0016005496c8026802b001c03d861d0016001c03d80230d160ef400a802705421fec046800700f610ec23840158016001c03d8023002a1a2c12083bd035e10ec238808d07fa06ac3378189004e0b843fd827d1d261a7414640158ce64d9c8b484e5020e005414d4073801601e2011c00700f6008c2b3807280f32fc46108cb1052e3142039c00700f61874003807b00461bd434580b70b32002c003807b0b6e02dc0c98d5927ea00640394023800e01ec25880b7000e01ec34585990b6e13943378263077a4464011805b032501ce0058be11692310c0548e4a804704440838368802b152c21f83e6800f001c00a811300460f747bf9141071647b428293d9004b001c00a802307160ad2011c0150226001c01193451efe4504282802507d24f62012c023002a001c2f7811309a6161c0c740238016008c00a80070bde4dac089819b1c7e07749a29141023a1414284850b004a01cc1d081d105ae2cec1ae8b7d0e8e0f32039c00b002a4dac638402584820fac279819f082246ac13982268047002c011801526d6330a011d369002b001c9978015004601cc29f81d1185a2caa011cc09002b001c9978073246601cc9a7853f002a30b410d857d0a1e008c88d93650106009403c40838a7e04540a18f2480f331dc63a8c4101a602ea011c0730a7e30b400a80070046217c04b8073002a008c06180790a7e30b49a78025804a020c0594025804a024405c402380f201cc29f8c2d002a4d3c1de80a3231e446403680f70182022c01180838e8e1d2c04940238116008c1ab80828117022c012809183a20552045c6e7004a315c16b809080f301cc29f8c2d002a001c045885f00f2025e0d78f2506f64f8c177946480f301cc00a808b01864d3c29f8c77012e0b6417780d300f1030e0039169262e0a9c28193e301860bbc157408b80e600549a780a3231e01b40608c77011631d4069c74318e5030629f83e70b7e0e5a059c0b3010502ee5178237107902e663b86e7004a315c04882dd06f102461ab81d10121008e04580230106074427780b905ba2dba011c6e700461af43e040b383a20e6c27740998abe103204bcc77011731d4418915d0115008e011809383a22dfa045c60109fe507c63e408383a22ce200ac0730a7e086c2be850f002a045426584510329)) (q (ReplayFast.packedGroup 6 0x4904224820e802317e42fe808728561fb41a686590252130c1c780110c0e473a0bcc04502f1066e7518e9d042a3a7a05dc5f91bc21c0418f8585002e17fc075857d0806112426282e9076202ec94e83ff07be02dc145801d02d606ac01c819b000e004a0d5d2a103531b8c06e8119038e2b94574864304d1067e0cf8403063e0f74414931f26aa0ffc999863b23f20dfc41a83130a22182c14f80b31db206960b781c70592089a0cfc0992215066e0bc855f28f21f5c5ea85a3058505e60758165264a1074092413b801615f42508a570c3a2184951800b0afa120c63f8a590e86446c50b861128f2281c0bc832b00f6059409d900a82f34c9451c416f846608aa0b3c0a3051e028c078805f000e00749a29389040e0d52051c2bf00be059c3eb825101460af411f813119d61afc9cc80ac82cf0ebc28a811c82b33d840b88f68828b015c91d904f02c504f60c3813c828711b46b5413d82ee3ae2097ca8d03ae078a04dc8db02de026a048c06523b501f614a8f4108d23d1202fc05f012201f208bc1df020902463eb920480fb017c8bc857e80bf0eec3868117025e0f9469a938b029601f402f8091016904be38a80230cc602b208bd369049d028e09c8ec7014504467b884b31e41042e0a782fd0339041ea11942e811f1c541da929d004501c60ac84790df1006e38a8663003648cc011402788322b540428ba8804b0d7c601401b80e2188c30c8317003614f4038869d0bea070409e82fe80374d6404781e70bea009c00d8025283a12f2013c08f00e2152c3158629004e006a047c1a5021501c698b807125de023a038c10727321b440388316820f041c98b853d0a0a4d641674107820e4c5c8bf935306fe182c28882cf020e45fc1bf811080e3050c08b9317020e17ec35185f500e24d64173812f04b214f489b860a82871b2c17f85070e4504be17382490c1614441674117a62e0694a2e810b020e1a9c2fa85fb0a7a49a48bf86cb06fe01c4088c60b021b14442bc41078e2a198c0888023034a041c2fa869903ce5174085c2c10e51041e38a86630222008c08386230c320c5a083c7150cc604440119317020e023e047810b0869041e08681110e2a198c01186ad0e0e041c9ac82e6822304342be410f88de11b47ed410d8e2a198c08684a300450436251869b28ba1a4c98b82be8217141416741078da21772049c2f707b604ba047d2d9015902260f881668107070c101810680bb492c02e91b480f347f40054023812602240478023001601e4240815a80f3002c81f81d9033d008e04780930046020c96c8093011e008c0418079002a0afa041c0790582100c04180070e5601ea041c0790142044416082b7076a04e4a31856d023a07ec0418d29021a06e40e1810b021d043611f81c7075206ac0d4825b256e1e3a03cd16b0576174a011c093011e40fc8b780370c52150c2738547021a01e435f808b022e14c4011410d821a07640dd407980f2045c1d2819a826307740e380f48113024c0b68089011e1ca40b6801a8223106415981428113073404480f502da51e40bd4089839a022404940f7828a51e454640898b2605b409883b5263a40fc0eb80f728f205e40878107151a02840888089085a0aaa07bc145037206a40d581af03c208fc15e808907464c5c9c0936705e20d6c30686bf01ee4c4a098c4070b5e15fa07fc605053502461c692208047066c07f81310046024404281b1061e1de43bb87950f4e0dac18d42cf8e52197c19942cd8e520e4419942c38586002a165c135026e2ce2099c13310a23122164c7e1046d0b1e41a8128858b4a2c81642c382521aaa160c037057d06c61d181b1034d0afe01e808b83b2022a15dc6d505f6186431185e10c361c1a15cc0070d8e12f215ad345006d0ace044808502210abe78c81751d290ab63aa8fb102ee3f1a138cc2301f209c2155d463040607c478e40ab83be1ca4055800a82f707740eb815482f3070c0eb817a822b04540eb8178840312e410042a99ff205d477942a7802e1972152c28719290a860c28ef882e706140b98ffa8533141c09e417d82fa06143df42978f8a28d45154295a1b243942358f46826721440998b54852716248c2428b8ab6137c28392b4850f32643218be684cf099c1498be484fb19bc91f4273839a002c049936b038e2b92138cc2301fa2bba134c74317e902ae95c80aa84cb075c5464229a3a2018c92840b385c60b7c1ee931f0afa08a4059829d19ba09e414e829f014218ec1328269176e2ee4135c60f174d09a6135827104d243cc33690ee84e33e9c05f8f5284d308bc834866d20c50996050863b08aa09cc14440b385be08a41ee83ff06fa15f498f80b305c609c43238bd5185a4e1c205945f054614ec00e863b04ca01bc0ca8d551db20104090818d04fa1bec134427d814209f45d78b95233e0d643708f4a84fb199c3a184150dc22e5a138c2df04520f742be931f016609e417182df0c7609c422a82731db109c631d86750e6e09ac0c682330e8609c2059c2e305be0f7427d916d269e504c14f80b325ea17f429d82290c761cdc139c26b0466071c54b860f151509c60e38a9684d72a540e38b0e84d31d5c04f8bc084cb08a413584550ce9098e0d581c70385094e0e6800c8273094c09c411d828a071c08e40838106071c08e81f1021d09861ee83af05ee) (ReplayFast.packedGroup 6 0x20c030902d088a40a40198ebf00aa1dbc011406180663afc11c902480ab00cc0c18ebe806701a478f803100c200cc0258fbb00aa01dc20184bc80ef01dc8eb8157016901a601980d900950186812803309a608240258069205211342238061205a409c81881210416172c3dd8fb51e3e003c7f48141230101a6019857d09ae3fa426a90350ede01640fe403388aa112c228902d2052409c812820b1f6a00cc26b85851fd101460c2800a80671154816902508a2409c22590290b9e088c808820b1f6a00cc220858502da3fa40e780511eb90126034804909ae3fa43b78083a02208848124049809205b40e787e9238e10ca034c16d0045018e25b925922e2072202cc5ff0159008e06d903480432d043a18b3e8037073409d400d80361ff400d82e5056e04e4011808f06060254044800d06ee08fc01081b51862026c07b8097029e042c1ac82030f5a1ec43d2878d072a08ec08f806903a9008609c800d047e0b9408e801b00b20252006c0950036016404a800d0136093a006c095011e0c0c00d82e500420164006849f03ed003617281390046023c04a800d05c6018c08e818d0105018e6ac80630205020e1d38263079e0b5202cc13900b2163c03d400d83320032010c089011e0c0c17282e328f210b4010819701060cbc6da80d1246e34aa010c0951862008c04783a70e1204e41728021029e025c1e782f126520bf2010d4790112008c04783a70e1204e417182b70042020c0e183cf05e20d6495b94450f121e3c3cd823b109602f4169402180360b8c1ef8de50112008c04783a70e1204e415b808504b61e3c3cb92b70ec20c3c0df8541004207cc2b2805d04ea1a540798e0d03410086172801b011e008c1d381390e120adc044808504b61e3c95b87970ec20c3c0df8537034e02543da830b01ba183401040978dbe025c31980d281370b8c123408985ca022404740958036026c2a4917b05ca026c1d9808f0606006c2a481b328f204e417180a303ca02a42ff809509da04ac64240a382c6026e011808f060604e400d82e5056e15fc18a811507ae026c09781f1093e07dc02580d9019a044402580df1d81026e384836303c6056c11f80850a6e0c1a047c0e3109a028c04782e505c603d4a3c83df1e92482c941809a81eb023c90d40a381c6023c00d91770fae15fa047c08f00363dfc071408f81c64ccc1ef824e8047198c01183db263e0b8c00d903f011e198c01182470261023e0aa817b28f2073407a401ba466006c17280a3011e48cc092801b05c6198c0a58023048e05ea0a5c2e305ca006c050814b08320494919813902c217fc15b939f0d7e1c1a0b0c265033a002c123842d066a053a047d2330cc6023a092d2330036093a058c1d7039a29d200dd47905c6006c09c81791442073458c401b829605840b4800b063a0b940b381250152016403d83b328f20b8c15b866300364a541a98023033e053c08f819d04060d643608f852112386c05891eb0c7a3cc483f846f210d067e9cf818d8d7e4e620b4c16102c751e41294161a8f20b9417192a302c2387c9f1816900160734035861d00f6058c9928b3902060b2c1018eb482f314fc10b416583ae0734539414b8296002c0b281d715a50596a3c81cd16a1052e0ed814b02c20b941718165258a2f5466e859d07be10b4318933303f22b4c5d38c47191e325c60a819707520f3c36082d482cb2d440a58161038e2b4a0b0c53f00b2084a0a5c2e317cd04f61d78488821b1424086412d83a2071c56640ff968a076453a40ed87e20ad4076800722823dfc25e85070a0a059c17c80fe824b51e40064121a0b20b12087c699054d03b61f8803680b30a0c02c405fa386017a010c1b7004103761d5825c8157021c2d0409f9fc6043c78a4071808a48d200cc09f096a1f24501807101561f2400c82cc8157027c3e480ab059a193c2a4803d03a2077c00582b9001902ae04f87c90ac20b340898a0307da02ac01e40b3827a0aa204fc6ed002e1c12038c7c9007900260ef8266800300042c287070012004622d845d093a0e22004c4dd0e0900062ff85f9002e161413c80090df600a4000857d089e090437d9075080600a43b78585024a00443eb910b06e630c420288290df201c43578ed9024202cc3ab81f1004e027c7918e910cfe3ca2008c6fb0b0a00441d793331dea12241ee826f101602dc32e828901ba046415281c704e6183c66580ed155100463b786fb0b0a03ac202812d00723a9400888290cba06a2092c585253a052c42683b1080a004631d87571db205bc04f81c715e100062fe85ff0df609e400b80bb00221bd41a281ed000201143eb8bd5058500061ed80eb024a0ebc95683231ba209bc41480010cba147c6964011817600443eb81650dd614e4920844f0e7902eea3c861d264a0592008c1290d0e14e4266400984f2161400b85fd0bfe1c0418f80bb07ba20a498f80a10012157c3eb859d19ba2f5420186490c763d54151812928563b640c6812101661b8c0f8862706b2092c795872f1e4d002613c80bb07ba4c7c41480a10e0216142fc85ff01d600242019355033e3a94414863b07ba4ccc98f80b3034a0a22004c27901760f7498f8179035646fc13c80bb105217fc1ee931f02f206ac09491c30c76447c380855b063e0024752816100220a0413090190a36143428f88248357))) (q (q (ReplayFast.packedGroup 6 0x19740158fa8814719740158fa4811f100c0238105000e03b49ad80d30f564b8c894845501b20ec4078863b00de0ba48a5832701461cda045c7590e0d00e677680d1018a3cf47cd803923bd015e047808a8057015c01540ab84aa468a023c119025e30c407881050286000c21780ff01aa05047e080470c7604f48a580a30155011e082806f000610bc08085070296051c2388c31025e03fc0c4815101aa03c42018fc10e0a1bc48e8810d003205041d8882904ae0ffc05b8081070a011c1428321098a02dc07880ab0cea04ec301815303d2308a0a9c6770cce3ea209dc76507021d0c2c1402b80562b9208cc0d508aa04160ca8001032503f607e8ae9020a071c5b44105820a043c65b410581fa2ba40e38b690fae04b41ef814507fe309c6658c9907624acc5dd40fd89a6001c00a813b039a2da202fc05f02510026089924b01c20022077c1250039035e31d80c9047902be0d1847b014101fe03f8c94814f036c082409d8926035203dc27100f61d44057408383ae077c566407b80f60c0c07e8082806300c408680a7022a115404e8d59008e160200dc1350035027e14482a301ad025e25480ee805317042de802904ee18ea015c02b15d102263a8809680e705bc0e2808880b7060404f4057838e0462027c007009100ae3218a9e800700ac00180d4808f0ba41368242805703ac02b805b0296141c071400380de055c269816d0896115400181890056011c87d8fdd097200b40e987eb22fa1da421185b5009e16c48289183220a0c0c06580c71e99011e0b684d302ae062401585b702a603ac023822f2096088c11a908d216620048e88d59053a145c2c48d27081d011e0b684d302ae062401581530b5a08040e787ef100a088c7e191d1276e17247f085f30cca08d41178fdf1f9223ac7dc402ba1aa437c1008fd28007055c22a844b09a605b40c78155063e013c039804721aa437c7fb90e1096e074c3f587e922fa1db4211802b00063d0c92280771f39013e02790fb0b66441a027c5ad0b5643f2023c4d3008e423c8488fef211a12dc0e787eb0fd245f43b684230056000c799924500ee3e1a023c22321f64004883804f065a12dc0e780470fd6000c8be842282ab112c22a815b02aa437c10a8073211d05562258073045e05520adc44b08aa414481d8223202e01ce039858c82af114406a41558432420203fc07f0ea21d0c63540698eea42fa010c0690041025604a8020807b00f4010414f82f200820a5c24d0041015602a8020828b176c01040b981720082000c0010041004600880208287449c01041418c3a008205dc0bb004104ee09d8020821b0434010413f8516008209cc2c7004104de13e802082630a640104017802e0082097d2d700410306060802081330264010412d8b3a0082095c21b0041007e00f8020824b165c01041238b460082090d36f0041047e3258020823b175c01041178c2e008208ac2790041044e8cd8020805300a4010411199ba0082087cbd50041042e63f8020820b48fc0104103a09a0082080d2b5004103fe991802081f720d401040f9a58a008207bd1f1004103d68f1802081e744ec01040f1a4660082076c4fb004103ae2ad802081d3157c01040e7893a0082071c5790041037e2ba802081bb14fc01040db8a7a008206cc53b004103562be802081a74bd401040cda52e3552064c1d7011102b6326818702ee3aea012c025052d01e69a7802080b31dec010c05900f1006e09b802104390036066853f256a006c06680d305be032409d92bb269e0034056947901a9006e06680c90035035632e80b7023205cc07581450541034e0068290819305e406640ad8192016602c80ac819b003405640c980d605e409d407f98d21d2c657406983160f6c5ea83af0db60bdc956836f00d2048c20e870706461bcc3ff88eb221201fc0f688290a3e043c69640ab815611542fc82291db102ae1468737045a16248e8408588322e9c0428ad280ff07d40554079857e0054078404b8d220842012c365004900f629f855f00fd005610f803d002a51e40258116802b087ca3c8015223601e201ed47900790056a3c82b9002902f678d81771e8d028e04481c702dd023e0478c970c262ee204dd16518ea025e3a58cca812b156c94b88010499023e308826a811732549608cc680fb0a540a1807c8113089c5468613046d020e57880f900f730bc07d8aba80d31b6ca1e40678016019c082810100d1019e082806900ce002a034c13b0759019e2ed80ac80c3041413c800a806f00dc02cc00d080500de251849f00b200f40ef800b006e044c0764059894600f4251808a805716b4015842280ab156c5fc4025852e28d40124007800e01ea025c0371efe059a024c12d01fd00ce02482b7080600ca024d233056e100c16b803c80670b5c16d8c72804700cc75f9025004608e481640478ee2073a011d02500663afc0118fe9008e05d402490352302036c1989029039e11243f4804b0eda0884074813f20223ed407380d50192019c78f8f6f00720ac2024c5df00663afc0118fe902ea17fc37d9033206e018c0569027002e113c222804b053240a4126804909ae2984338867d20624664817402380663afc01181872049008e0198ebf00aa40a4024802308b20184816800b093a016202ac0331d7e0184816844901be012a011c0331d7e) (ReplayFast.packedGroup 6 0x38402c808d018602d2022c03300de00b404c801a806b3bbc0688f3e8057001c071400f801e02940ca4029829a000a011c07b10a500860788cb2803b03c4663401b81e20bb2000c00701f6001c000870702460084095802b003643041c4831f2522033422d401b80a21aac00d80210056007403a925d022100760008707003a1b64015801b004e03c4028811300ae49ac02686c501da04ea00ec007003a00ac091812b238a006c01380010d6603c40288021051a0ebc3eb820d019e01d493582e904fe015c0f5813b009900760158035101e0444003812b0056012200dc0010e0e0144355801b0b8a00040288021003616248e8817c80370f74013800126660a32000c0510002023c3554001800e0144095802b00024304948809d00361124059401b800e0004089801b0246017c028802b0256430494880170bf20084928812700c600fc752806b000e01440568113024603c4095819b027620a402282af02ee3a3a00dc00700be0004028802b0256430494880ad01e2005c0898021003a006c011818300a1009e00381248043001c0158067000e008437a8705004e057c07885fd0e0205741ed811d0256048c00085f9010e01a407980df014e04c42868055013a013c22684450dba08140bf86f722c200a402580af00b601f2034c0210dea1c14224813e809f0ebc95680ab0fa5009e2728449026d008608a802101e2013a010c007004e0084028812b00560284009882901262064083867a809f4d74003802700420144095806900be18ec02780730179013e02785e480bf001c095802b28b6017a027c01d008a013a034c007004e0084028812b00ae049400e863b008a08f40b781351e26060478c4045883200a2013c00700a20f6c095802b02220514087812d0fae0ffc07880ef058604e41d884b301ae13ac013402180a20084355802b00d10086003802b008a04ac0388021237d003607d800780da001c006840280db001c02881d7039a03a453a403781e23322003c0eb00da001c01b40038006064a036c06d01d248a2036c0e92449013e09a804e80d34fcc18240678246002a031c097029501760788c7280af013c0bb81711fb101460158066809f027480280e71ffa014404e900500ae3aec2288fff00ba401c0b68081009d015e02e8057200d017604e900508aa3aec0c1809d200a1124801800b0056017480686fb201e139426a84bc80bb0274802844f00c63ffa02bc2391ff9013e0f78fb2809b05640c081771eb5012605883ac80873b8c26a8eec806f03a4024402981aa00a401b8c97192a1d446304029992e00a401b8c950e863262014c02b0016010c0b28019023a03b4015800b008600dc089811100ba09ec46d942328663dec0608829005203249f9809e808700dc021807900fd010e00a8037029e002c64a812b001a01e41d980bb264a0504200813307ba045c09d8287016e3daa011c1851d6d00162f8802d009a015c034845f000a4ba420f80430922171c7d59273076e03dc08d811f0bb212b4980804f0321001601685f100d2117c036804d000a08c4011406980da0134016844300ee02142f8802d009a01dc036816d044a07bc0318fbf00d241e2042c22520dd01b6026802d00da01de94b926f251d01b6016816d009a01b403b8ee103de3ab42f892e9063e123203bc5f108861a0a036c02d00da0274772406d805a01340b685f108863b842d681ef1d5a01b42f985cd0ba23bb476792970dea4a3a036c803233a073c0e484d3096e4a3c7758069863e4ba202bc1430be200b42b9804c80a713743479186809b00b42f8845d01ce022a016c09d010201a4047805700060214225806f00da00ac0b680a3012a12f48a281cb009a42dc7e684b903a600b43f5404d805612f4075816d0b9e073c3f491c7086e014c02680a9041641bc03b8f92815303ac0158fbf1ebe01de40080770a0e06b402440a3a17a3f2410590b2812b0204034808f00ae01bc0b68095216e3f3425c802d0fd60722016c02d22fa1da421185a70b6a16c481690c703fe032c18180c71e71025626a806900ae000c04a90b90ede088c837409580ae1354040800304163f443b782231f7d015e047808100d205b402b406988a2111c85d90a7011e00ac0018069014612f2034c131214e023c04081cb012a01a2051c4d521861dbc034408f88aa0352042d0b5217e429c1058fca810306240014057a14642a40f78fc6809f01940b580f5052603da001c003009e03a4070404f8056011e0a78048806300ac0244003806200ac001804e806303e46ac802b01e20bb406a818f08aa1c1c017c31f03f9000e0018101085e1382015c0d50806011c082800701e2023c017935902160ed4096810d01b2347c14283ff070e0f7405b8081091201b4042802b00ae00c42b58ae0806300c407e408582121b0a02bc0e5163100c60188b2b048a2ce2018c0a9038e448c561402f808e041400380f1003a039c225845500620ec41d7914b00ae0214050863b1e9e135c39b84d51e361dbc0174031820a1154225845101ce011c00e808f0806001c0788489253a145416f865d016e034c0c4802b014604ec05f803121ed028e32e80a309ae3daa069c1050a2a100c078848905be4a740238007031e10a4a1180b70cba00ac05f80d31f463d8c1058fa0817f197409d80bf1eb103661be92f681a7)) (q (ReplayFast.packedGroup 4 0x4007800b09d600340138c6d00421d4465a40078006001409080b90182005c08e800100661c1c12f85c30da21b640038129001200947e34007801e134c016805308b5001600b8707002e0454000800f09a600cc00d8011000e053c01680051fe6135c26c90bd219200ec8c380130ef9001e0088001003604740038115001600cc00b802f05590046000801b023a00cc00b8115001e134c00e801f001639fc008874e803f0074000801b0066005c08a802d0eb1007600784d30122137400f40158006022400a4019800631d489f805c801f009c0078001097a006400e8015802a000a00ec00100b9005601b87470039003e0008003097a006404d400981e2008a003c0070e71000e0008003008e000491480488007000c00a80608007000c000804480070654001814901f200240078041007e116c92986e2801f001c0918195000200a425e8003006603e40a780090132006c01a800f00721b7c858866b04423bba01cc039008613540628f948013002401e8015802a0004041403d80120734000922680130024000803d008e01260009224807b019426e8115001600a48c285f90e0900260038001000600f48f0800900cd00f600380030002048c01e4009800e03c48de800902e500f600380dd01be002c224844303be07345a2803d037a) (ReplayFast.packedGroup 1 0x1580030002036c00a8018800701e400280070242000c1f582a3020600c2001c003022a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27671 : (runProg 6 (evenMask 217) (s27671,get4 s27671 0) p27671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h72 h80 h84 h92 h100 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,Z7364,(R u1 Z3 1)⟩,⟨Z934,Z4925,Z934,Z934⟩,⟨(R (R Z1656 u80 80) u128 128),Z5580,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2682 49),Z6470,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4118,(R Z7579 u92 92),Z244⟩,⟨Z1147,Z5072,Z1147,Z1147⟩,⟨Z1964,Z5739,Z1964,Z1964⟩,⟨Z2856,Z6684,Z2856,Z2856⟩⟩,⟨⟨Z482,Z4348,(R Z7747 u128 128),Z482⟩,⟨Z1304,Z5208,Z1304,Z1304⟩,⟨(R u45 Z2305 45),Z5996,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),Z6869,(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 Z581 44),Z4595,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1487 93),Z5309,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z6156,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,(R Z7094 u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,Z7498,(R u65 Z31 65)⟩,⟨(R u20 Z997 20),(R (R Z4971 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1735 u36 36),(R (R Z5627 u39 39) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2769,(R Z6512 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z297 u72 72),Z4168,(R Z7629 u128 128),(R Z297 u72 72)⟩,⟨Z1182,Z5108,Z1182,Z1182⟩,⟨Z2070,Z5800,Z2070,Z2070⟩,⟨Z2882,Z6736,Z2882,Z2882⟩⟩,⟨⟨Z504,Z4422,Z504,Z504⟩,⟨(R Z1354 u92 92),Z5231,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2328 109),Z6032,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z6948 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4642 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z5460,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R Z6252 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,(R Z7124 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R Z7517 u92 92),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R (R Z5004 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R (R Z5655 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z356 8),Z4210,Z7662,(R u8 Z356 8)⟩,⟨(R u20 Z1206 20),Z5129,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2170,(R (R Z5828 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2965,(R Z6795 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z537,Z4492,Z537,Z537⟩,⟨Z1386,Z5257,Z1386,Z1386⟩,⟨(R u109 Z2360 109),Z6070,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,(R Z6982 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z774 u80 80),Z4680,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1536 93),Z5492,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),(R Z6358 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,(R Z7216 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R Z7556 u128 128),(R u65 Z127 65)⟩,⟨Z1119,Z5043,Z1119,Z1119⟩,⟨(R u45 Z1879 45),(R (R Z5717 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2839 u103 103),Z6610,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z372 8),Z4246,(R Z7702 u92 92),(R u8 Z372 8)⟩,⟨Z1231,(R (R Z5166 u39 39) u103 103),Z1231,Z1231⟩,⟨(R Z2237 u108 108),Z5958,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z6819,Z3018,Z3018⟩⟩,⟨⟨Z559,Z4530,Z559,Z559⟩,⟨(R u20 Z1424 20),(R (R Z5286 u39 39) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2420 109),Z6114,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,(R Z7042 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4904,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1583 93),Z5537,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,Z7390,(R u65 Z19 65)⟩,⟨(R Z983 u84 84),Z4930,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5600 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),Z6478,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4130,(R Z7585 u92 92),(R u8 Z263 8)⟩,⟨Z1158,Z5091,Z1158,Z1158⟩,⟨Z1972,Z5748,Z1972,Z1972⟩,⟨Z2863,(R Z6697 u128 128),Z2863,Z2863⟩⟩,⟨⟨Z488,Z4368,Z7789,Z488⟩,⟨Z1311,(R (R Z5214 u39 39) u103 103),Z1311,Z1311⟩,⟨(R u109 Z2315 109),Z6008,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6877 u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z593,Z4616,Z593,Z593⟩,⟨(R u93 Z1491 93),Z5434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z6186,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3508,Z7101,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7503,(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),Z4978,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1754 100),Z5632,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2774,(R Z6520 u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z308 8),Z4176,(R Z7637 u92 92),(R u8 Z308 8)⟩,⟨Z1193,Z5113,Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z5809,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2889,Z6744,Z2889,Z2889⟩⟩,⟨⟨Z508,(R (R Z4439 u39 39) u103 103),Z508,Z508⟩,⟨(R Z1359 u92 92),Z5238,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2332 45),Z6047,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u128 128),Z6956,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z715,(R (R Z4647 u39 39) u103 103),Z715,Z715⟩,⟨(R u29 Z1508 29),Z5474,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3568,Z7159,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R (R Z7521 u92 92) u128 128),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5022,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1850 100),Z5674,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2815,(R Z6565 u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z360 8),Z4219,Z7676,(R u8 Z360 8)⟩,⟨(R u8 Z1211 8),Z5136,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2183 u108 108),(R (R Z5834 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2972 u60 60),Z6801,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z543,Z4500,Z543,Z543⟩,⟨Z1406,Z5263,Z1406,Z1406⟩,⟨(R u109 Z2364 109),Z6082,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3272,(R Z6988 u92 92),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z780 16),Z4694,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1555 29),Z5501,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6382,Z2575,Z2575⟩,⟨Z3620,Z7229,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4092 u39 39) u103 103),(R Z7560 u128 128),Z141⟩,⟨Z1131,Z5053,Z1131,Z1131⟩,⟨Z1936,Z5723,Z1936,Z1936⟩,⟨Z2843,Z6624,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),Z4252,(R (R Z7711 u92 92) u128 128),(R u1 Z408 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5171 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u44 Z2243 44),Z5966,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3029 124),Z6824,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z563,Z4536,Z563,Z563⟩,⟨(R u29 Z1468 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6124,Z2435,Z2435⟩,⟨Z3413,(R Z7057 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4909,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z5553,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3725,Z7308,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,Z7489,(R u65 Z23 65)⟩,⟨Z988,Z4935,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2749,Z6488,Z2749,Z2749⟩⟩,⟨⟨Z283,Z4138,Z7602,Z283⟩,⟨Z1170,Z5096,Z1170,Z1170⟩,⟨Z1976,(R (R Z5790 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2867,Z6717,Z2867,Z2867⟩⟩,⟨⟨Z496,(R (R Z4391 u39 39) u103 103),Z7835,Z496⟩,⟨Z1323,Z5220,Z1323,Z1323⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6897,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z4623 u39 39) u103 103),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1495 93),Z5445,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z6204,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,(R Z7107 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z7508,(R u65 Z62 65)⟩,⟨(R u20 Z1005 20),Z4986,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5637,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2778,(R (R Z6530 u92 92) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z347 u72 72),Z4188,(R (R Z7642 u92 92) u128 128),(R Z347 u72 72)⟩,⟨Z1198,Z5118,Z1198,Z1198⟩,⟨(R u109 Z2122 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6761,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨Z1370,Z5243,Z1370,Z1370⟩,⟨(R u45 Z2336 45),Z6054,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3233,(R Z6960 u92 92),Z3233,Z3233⟩⟩,⟨⟨(R Z721 u80 80),Z4652,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z5480,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6284,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3577,Z7176,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,Z7533,(R u1 Z103 1)⟩,⟨Z1102,(R (R Z5029 u39 39) u103 103),Z1102,Z1102⟩,⟨(R u100 Z1857 100),(R (R Z5682 u39 39) u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2822,Z6580,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4224 u39 39) u103 103),(R Z7684 u128 128),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u8 Z1215 8),Z5143,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2188 u108 108),Z5855,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2983 124),(R Z6807 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z547,Z4519,Z547,Z547⟩,⟨(R Z1410 u92 92),(R (R Z5277 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3279,(R Z7015 u128 128),Z3279,Z3279⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4706,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6402,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,Z7236,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4099,Z7569,(R (R Z188 u72 72) u84 84)⟩,⟨Z1135,Z5062,Z1135,Z1135⟩,⟨Z1945,(R (R Z5727 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2848,Z6660,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R Z7725 u92 92),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z5176,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5980,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3033 124),(R Z6829 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4546,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1472 29),Z5297,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6134,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3430,(R Z7084 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u20 Z894 20),Z4914,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1606,(R (R Z5561 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2628,(R Z6450 u92 92),Z2628,Z2628⟩,⟨Z3732,(R Z7332 u92 92),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z7493,(R u65 Z27 65)⟩,⟨(R u20 Z993 20),Z4959,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1729,Z5621,Z1729,Z1729⟩,⟨Z2762,(R Z6500 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z293,(R (R Z4158 u39 39) u103 103),Z7624,Z293⟩,⟨Z1175,Z5101,Z1175,Z1175⟩,⟨(R u8 Z2046 8),(R (R Z5795 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2873,Z6726,Z2873,Z2873⟩⟩,⟨⟨Z500,Z4408,Z500,Z500⟩,⟨Z1330,(R (R Z5227 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3179,(R Z6921 u92 92),Z3179,Z3179⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4632 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5455,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),Z6220,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,Z7114,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7512 u92 92),(R u65 Z66 65)⟩,⟨(R u20 Z1009 20),(R (R Z4994 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1799 100),Z5643,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2783,Z6540,Z2783,Z2783⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4200,Z7650,(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 Z1202 20),Z5122,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u44 Z2151 44),(R (R Z5823 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2933 113),Z6771,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,Z4467,Z530,Z530⟩,⟨Z1382,(R (R Z5250 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2356 109),Z6062,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),Z6976,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z750,Z4668,Z750,Z750⟩,⟨(R u93 Z1532 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z6351,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3593,Z7206,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,Z7544,(R u65 Z117 65)⟩,⟨Z1114,(R (R Z5034 u39 39) u103 103),Z1114,Z1114⟩,⟨(R (R u100 Z1866 100) u108 108),Z5688,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2835,Z6592,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4234,(R Z7692 u92 92),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u20 Z1219 20),Z5160,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u44 Z2199 44),Z5868,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z2987 124),Z6813,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z555,(R (R Z4524 u39 39) u103 103),Z555,Z555⟩,⟨(R u20 Z1415 20),Z5281,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2398 45),(R Z6098 u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3324,(R Z7033 u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4718,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1569 29),Z5525,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3647,(R (R Z7247 u92 92) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,Z7575,(R u65 Z226 65)⟩,⟨Z1143,Z5067,Z1143,Z1143⟩,⟨Z1949,Z5732,Z1949,Z1949⟩,⟨Z2852,Z6676,Z2852,Z2852⟩⟩,⟨⟨Z471,(R (R Z4338 u39 39) u103 103),(R (R Z7731 u92 92) u128 128),Z471⟩,⟨(R u93 Z1286 93),Z5183,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),(R Z5988 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R Z6835 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z576 16),Z4552,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1483 29),Z5303,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6148,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3455,Z7089,Z3455,Z3455⟩⟩,⟨⟨(R Z930 u84 84),Z4920,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1628,Z5566,Z1628,Z1628⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6458,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,⟨Z3763,(R Z7345 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R Z7369 u128 128),(R u1 Z5 1)⟩,⟨(R u20 Z941 20),Z4926,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z5587,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2708 113),Z6472,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4119,(R Z7580 u92 92),Z247⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨Z1966,Z5743,Z1966,Z1966⟩,⟨Z2857,(R Z6688 u128 128),Z2857,Z2857⟩⟩,⟨⟨Z483,Z4356,Z7761,Z483⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u45 Z2312 45),Z5998,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6873 u128 128),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4600,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1488 93),Z5312,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2496 49),Z6162,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R Z7500 u128 128),(R u65 Z32 65)⟩,⟨(R u20 Z998 20),Z4974,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1736 u36 36),(R (R Z5628 u39 39) u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2771,(R Z6514 u92 92),Z2771,Z2771⟩⟩,⟨⟨Z298,Z4170,(R Z7633 u92 92),Z298⟩,⟨Z1184,Z5109,Z1184,Z1184⟩,⟨(R u100 Z2073 100),Z5803,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2885,(R Z6737 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z505,Z4426,Z505,Z505⟩,⟨(R Z1355 u92 92),Z5233,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩,⟨(R Z3205 u128 128),Z6949,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4643 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1505 29),Z5462,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z6256,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,Z7133,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7518 u92 92),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z5005,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1845 100),Z5658,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2796,Z6556,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z357 8),Z4211,Z7665,(R u8 Z357 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5130 u39 39) u103 103),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2172,(R (R Z5830 u39 39) u103 103),Z2172,Z2172⟩,⟨(R Z2967 u60 60),Z6796,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z539,Z4494,Z539,Z539⟩,⟨Z1400,Z5259,Z1400,Z1400⟩,⟨(R u109 Z2361 109),Z6072,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3266,(R Z6983 u92 92),Z3266,Z3266⟩⟩,⟨⟨Z776,Z4688,Z776,Z776⟩,⟨Z1552,Z5494,Z1552,Z1552⟩,⟨(R u113 Z2556 113),(R Z6360 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7218,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,Z7557,(R u65 Z128 65)⟩,⟨Z1121,Z5047,Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z5718,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,Z6612,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4248,(R Z7706 u92 92),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1236,(R (R Z5167 u39 39) u103 103),Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z5960,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3023 u60 60),Z6820,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z560,Z4531,Z560,Z560⟩,⟨(R u20 Z1427 20),(R (R Z5287 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2421 109),Z6118,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,Z7049,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z796 16),Z4906,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1590 93),Z5538,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,Z7267,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z7391 u128 128),(R u65 Z20 65)⟩,⟨(R Z984 u84 84),Z4931,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5601,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,Z6480,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4132,(R (R Z7587 u92 92) u128 128),Z267⟩,⟨Z1161,Z5093,Z1161,Z1161⟩,⟨Z1973,Z5749,Z1973,Z1973⟩,⟨Z2864,(R Z6705 u128 128),Z2864,Z2864⟩⟩,⟨⟨Z489,Z4378,Z7810,Z489⟩,⟨Z1317,Z5216,Z1317,Z1317⟩,⟨(R u109 Z2316 109),Z6010,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6879,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4618,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z6188,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3510,Z7102,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7504,(R u1 Z42 1)⟩,⟨(R u20 Z1002 20),Z4980,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨Z2775,(R Z6524 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R Z326 u39 39),Z4182,(R Z7638 u92 92),(R Z326 u39 39)⟩,⟨Z1195,Z5114,Z1195,Z1195⟩,⟨(R u109 Z2115 109),Z5810,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2890 u128 128),Z6748,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z509,(R (R Z4440 u39 39) u103 103),Z509,Z509⟩,⟨Z1360,(R (R Z5239 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2333 45),Z6049,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z6957,Z3209,Z3209⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4648 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1509 29),Z5475,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),Z6274,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,Z7165,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,Z7522,(R u1 Z99 1)⟩,⟨Z1091,Z5023,Z1091,Z1091⟩,⟨(R u100 Z1851 100),Z5675,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2817,(R Z6566 u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4220,Z7679,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u20 Z1212 20),Z5137,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2184 u108 108),(R (R Z5837 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2973 124),Z6803,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z544,Z4506,Z544,Z544⟩,⟨(R Z1407 u92 92),Z5264,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2365 109),Z6084,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3273,(R Z6990 u92 92),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z781 16),Z4696,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1556 29),Z5502,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3632,Z7230,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z4093,(R Z7565 u128 128),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1132,Z5056,Z1132,Z1132⟩,⟨Z1937,Z5724,Z1937,Z1937⟩,⟨Z2844,(R Z6628 u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R Z7718 u92 92),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),Z5172,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2246 44),Z5974,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3030 124),Z6826,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z564,Z4538,Z564,Z564⟩,⟨(R u29 Z1469 29),Z5292,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6126 u92 92),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3417,Z7064,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4910,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z5554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z6436,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3726,Z7312,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7490 u92 92),(R u65 Z24 65)⟩,⟨(R u20 Z990 20),Z4936,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z6490 u128 128),Z2750,Z2750⟩⟩,⟨⟨Z290,Z4146,Z7606,Z290⟩,⟨Z1171,Z5097,Z1171,Z1171⟩,⟨Z2030,(R (R Z5791 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2869,Z6719,Z2869,Z2869⟩⟩,⟨⟨Z497,(R (R Z4392 u39 39) u103 103),Z7844,Z497⟩,⟨Z1327,Z5221,Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z6018,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6901,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4627 u39 39) u103 103),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1496 93),Z5449,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z6212,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,Z7108,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7509,(R u65 Z63 65)⟩,⟨(R u20 Z1006 20),Z4990,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5638,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2780,(R (R Z6532 u92 92) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4195,Z7643,(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,(R (R Z5119 u39 39) u103 103),Z1199,Z1199⟩,⟨Z2133,(R (R Z5819 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z6763 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z4456,Z518,Z518⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨(R u45 Z2337 45),Z6056,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3234,Z6962,Z3234,Z3234⟩⟩,⟨⟨Z722,Z4656,Z722,Z722⟩,⟨(R u93 Z1529 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2530 49),(R Z6290 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3585,(R Z7187 u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,Z7540,(R u1 Z104 1)⟩,⟨Z1107,(R (R Z5030 u39 39) u103 103),Z1107,Z1107⟩,⟨(R u100 Z1860 100),(R (R Z5683 u39 39) u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2828,Z6582,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z365 8),Z4227,(R Z7687 u128 128),(R u8 Z365 8)⟩,⟨Z1216,(R (R Z5157 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨(R u124 Z2984 124),Z6808,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z548,Z4520,Z548,Z548⟩,⟨(R Z1411 u92 92),Z5278,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3280,Z7022,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4708,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1566 29),Z5516,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z6404,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3639,(R Z7239 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z194,Z4102,Z7570,Z194⟩,⟨Z1137,Z5064,Z1137,Z1137⟩,⟨Z1946,(R (R Z5728 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2849,Z6664,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z447 65),Z4327,(R (R Z7726 u92 92) u128 128),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z5177,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z5982,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u124 Z3034 124),(R Z6831 u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4548,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1473 29),Z5299,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u16 Z2455 16),Z6136,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3451,Z7085,Z3451,Z3451⟩⟩,⟨⟨Z926,Z4916,Z926,Z926⟩,⟨Z1624,(R (R Z5562 u39 39) u103 103),Z1624,Z1624⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z6452 u92 92),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3733,Z7337,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,Z7495,(R u65 Z28 65)⟩,⟨(R u20 Z994 20),Z4961,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1730,Z5623,Z1730,Z1730⟩,⟨Z2763,(R Z6502 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4159 u39 39) u103 103),Z7625,(R Z294 u72 72)⟩,⟨Z1179,Z5103,Z1179,Z1179⟩,⟨(R u8 Z2050 8),Z5796,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2876,Z6727,Z2876,Z2876⟩⟩,⟨⟨Z501,Z4414,Z501,Z501⟩,⟨Z1332,Z5228,Z1332,Z1332⟩,⟨(R u109 Z2324 109),(R Z6026 u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3180,Z6927,Z3180,Z3180⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4634 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z5456 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7513 u92 92),(R u65 Z67 65)⟩,⟨(R u20 Z1010 20),Z4995,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u100 Z1800 100),Z5646,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2784,Z6546,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),Z4203,Z7652,(R Z352 u103 103)⟩,⟨Z1203,Z5125,Z1203,Z1203⟩,⟨(R u44 Z2152 44),(R (R Z5824 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2934 113),(R Z6778 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4470,Z531,Z531⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R u109 Z2357 109),Z6064,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3259 u128 128),Z6977,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4671,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z6352,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3594,Z7207,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R Z7545 u128 128),(R u65 Z118 65)⟩,⟨Z1116,(R (R Z5035 u39 39) u103 103),Z1116,Z1116⟩,⟨(R (R u100 Z1868 100) u108 108),Z5698,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2836 u103 103),(R Z6600 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z369 8),Z4236,(R Z7693 u92 92),(R u8 Z369 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5161,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z6815,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z556,Z4526,Z556,Z556⟩,⟨Z1416,Z5283,Z1416,Z1416⟩,⟨(R u109 Z2409 109),(R Z6100 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,Z7037,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4720,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1580 93),Z5527,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3649,Z7249,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,Z7576,(R u65 Z227 65)⟩,⟨Z1144,Z5068,Z1144,Z1144⟩,⟨Z1950,Z5733,Z1950,Z1950⟩,⟨Z2853,Z6678,Z2853,Z2853⟩⟩,⟨⟨Z472,(R (R Z4340 u39 39) u103 103),Z7735,Z472⟩,⟨(R u93 Z1287 93),Z5185,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3080 124),(R Z6836 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4590 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1484 93),Z5305,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6150,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3456,Z7091,Z3456,Z3456⟩⟩,⟨⟨(R Z931 u84 84),Z4922,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5567,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u124 Z2665 124),Z6460,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3773,(R Z7349 u92 92),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7376 u128 128),(R u1 Z9 1)⟩,⟨Z979,Z4928,Z979,Z979⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5593,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2714 113),Z6474,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4122,(R Z7582 u92 92),(R u8 Z261 8)⟩,⟨Z1154,Z5089,Z1154,Z1154⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨Z2858,Z6692,Z2858,Z2858⟩⟩,⟨⟨Z485,Z4364,Z7782,Z485⟩,⟨Z1309,Z5211,Z1309,Z1309⟩,⟨(R u109 Z2313 109),Z6000,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z6875,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4604,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2503 49),Z6184,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3464,(R Z7096 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7501 u92 92),(R u65 Z34 65)⟩,⟨(R u20 Z999 20),Z4975,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1749 100),(R (R Z5630 u39 39) u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2772,(R Z6516 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R Z299 u72 72),Z4172,(R Z7634 u92 92),(R Z299 u72 72)⟩,⟨Z1186,Z5110,Z1186,Z1186⟩,⟨(R (R Z2080 u72 72) u103 103),Z5806,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2887 u128 128),Z6742,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z506,Z4427,Z506,Z506⟩,⟨(R Z1356 u92 92),Z5234,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2330 45),Z6036,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3206 u128 128),Z6951,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4644 u39 39) u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),Z6258,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,Z7141,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7519 u92 92),Z88⟩,⟨(R u93 Z1077 93),Z5007,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1847 100),Z5661,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2805,Z6560,Z2805,Z2805⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4212,(R Z7666 u128 128),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1209 8),Z5131,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2179,(R (R Z5831 u39 39) u103 103),Z2179,Z2179⟩,⟨(R Z2969 u60 60),Z6798,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z541,Z4496,Z541,Z541⟩,⟨Z1402,(R (R Z5260 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3267,(R Z6984 u92 92),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z778 16),Z4691,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1553,Z5495,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,Z7224,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4090 u39 39) u103 103),Z7558,(R u65 Z129 65)⟩,⟨Z1122,Z5049,Z1122,Z1122⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2841,Z6616,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z376 8),Z4250,(R Z7707 u92 92),(R u8 Z376 8)⟩,⟨Z1242,(R (R Z5168 u39 39) u103 103),Z1242,Z1242⟩,⟨(R Z2239 u108 108),Z5962,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3026 124),Z6821,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z561,Z4533,Z561,Z561⟩,⟨(R u20 Z1430 20),(R (R Z5288 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2424 109),Z6120,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3386,Z7054,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4907,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1591 93),Z5541,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3707,(R Z7271 u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7396 u128 128),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z4932,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z6482,Z2734,Z2734⟩⟩,⟨⟨Z281,Z4134,Z7588,Z281⟩,⟨Z1167,(R (R Z5094 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1974,Z5752,Z1974,Z1974⟩,⟨Z2865,(R Z6708 u128 128),Z2865,Z2865⟩⟩,⟨⟨Z491,Z4388,(R Z7811 u128 128),Z491⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨(R u109 Z2317 109),Z6012,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6887,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4619,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z6192 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3512,Z7104,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7506,(R u1 Z44 1)⟩,⟨(R u20 Z1003 20),(R (R Z4983 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1763,Z5634,Z1763,Z1763⟩,⟨Z2776,(R Z6526 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z340,Z4184,(R Z7640 u92 92),Z340⟩,⟨Z1196,Z5115,Z1196,Z1196⟩,⟨(R u109 Z2116 109),Z5813,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u128 128),Z6752,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z510,Z4447,Z510,Z510⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z6958 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u80 80),Z4650,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1510 29),Z5476,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2525 49),Z6276,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3574,(R Z7166 u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4055,Z7523,(R u1 Z101 1)⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨(R u100 Z1854 100),Z5679,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2818,(R Z6568 u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4222 u39 39) u103 103),Z7680,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u20 (R u8 Z1213 8) 20),(R (R Z5140 u39 39) u103 103),(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z2185 u108 108),Z5839,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2975 124),(R Z6805 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z545,Z4510,Z545,Z545⟩,⟨(R Z1408 u92 92),Z5266,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2382,Z6086,Z2382,Z2382⟩,⟨Z3274,Z7003,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4702,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1557 29),Z5505,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),Z6394,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3633,Z7232,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4094,(R Z7567 u92 92),(R u100 Z176 100)⟩,⟨Z1133,Z5058,Z1133,Z1133⟩,⟨Z1940,(R (R Z5725 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2845,Z6654,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z440 65),Z4316,(R (R Z7722 u92 92) u128 128),(R u65 Z440 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5173,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 Z2249 44),Z5977,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3031 124),Z6827,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z565,Z4539,Z565,Z565⟩,⟨(R u29 Z1470 29),Z5293,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2452 44),Z6130,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3422,Z7082,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4912,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),Z5555,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),Z6440,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3729,Z7320,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,Z7491,(R u65 Z25 65)⟩,⟨(R u20 Z991 20),Z4954,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5617 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2754,(R Z6492 u128 128),Z2754,Z2754⟩⟩,⟨⟨Z291,Z4148,Z7618,Z291⟩,⟨Z1172,Z5098,Z1172,Z1172⟩,⟨Z2044,(R (R Z5792 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2870,(R Z6720 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z498,Z4402,(R Z7845 u128 128),Z498⟩,⟨Z1328,Z5223,Z1328,Z1328⟩,⟨(R u109 Z2321 109),Z6020,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6909,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4630 u39 39) u103 103),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1497 93),Z5450,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z6214,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7510,(R u65 Z64 65)⟩,⟨(R u20 Z1007 20),Z4991,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5639,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2781,Z6536,Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4196,Z7644,(R (R Z349 u72 72) u103 103)⟩,⟨Z1200,Z5120,Z1200,Z1200⟩,⟨Z2136,(R (R Z5821 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6766,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨Z1380,Z5246,Z1380,Z1380⟩,⟨(R u45 Z2338 45),(R Z6058 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3235,(R Z6971 u92 92),Z3235,Z3235⟩⟩,⟨⟨Z724,Z4659,Z724,Z724⟩,⟨(R u93 Z1530 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),Z6349,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,Z7203,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,Z7542,(R u65 Z115 65)⟩,⟨Z1108,(R (R Z5031 u39 39) u103 103),Z1108,Z1108⟩,⟨(R u100 Z1863 100),(R (R Z5685 u39 39) u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2831,Z6584,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z366 8),Z4228,(R Z7688 u92 92),(R u8 Z366 8)⟩,⟨(R u8 Z1217 8),Z5158,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2197 44),Z5864,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z2985 124),Z6810,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z550,(R (R Z4522 u39 39) u103 103),Z550,Z550⟩,⟨Z1412,Z5279,Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z6094,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3284,Z7029,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z787 16),Z4714,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1567 29),Z5521,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R Z6406 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3642,(R Z7242 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4104,Z7572,(R u1 Z195 1)⟩,⟨Z1140,(R (R Z5065 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1947,(R (R Z5730 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2850,Z6668,Z2850,Z2850⟩⟩,⟨⟨Z455,Z4334,(R Z7728 u92 92),Z455⟩,⟨(R u29 Z1261 29),Z5179,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z5984,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u124 Z3035 124),(R Z6833 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4550,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1474 29),Z5301,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6138,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3452,Z7086,Z3452,Z3452⟩⟩,⟨⟨Z927,Z4917,Z927,Z927⟩,⟨(R u16 Z1625 16),(R (R Z5564 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u124 Z2659 124),Z6454,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3738,Z7341,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,Z7496,(R u65 Z29 65)⟩,⟨(R u20 Z995 20),Z4965,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1733 u36 36),(R (R Z5625 u39 39) u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2764,(R Z6504 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4160 u39 39) u103 103),(R Z7626 u128 128),(R Z295 u72 72)⟩,⟨Z1180,Z5106,Z1180,Z1180⟩,⟨(R u100 Z2067 100),Z5797,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2878,Z6734,Z2878,Z2878⟩⟩,⟨⟨Z502,Z4416,Z502,Z502⟩,⟨Z1343,Z5229,Z1343,Z1343⟩,⟨(R u109 Z2325 109),(R Z6028 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3181,Z6946,Z3181,Z3181⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4635 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5457,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z6246,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3539,(R Z7119 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7514 u92 92),(R u65 Z68 65)⟩,⟨(R u20 Z1014 20),Z4996,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u100 Z1801 100),Z5648,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2785,Z6548,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z354 8),Z4204,Z7654,(R u8 Z354 8)⟩,⟨(R u8 Z1204 8),Z5126,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2156,(R (R Z5826 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2942,Z6793,Z2942,Z2942⟩⟩,⟨⟨Z534,Z4480,Z534,Z534⟩,⟨Z1384,Z5254,Z1384,Z1384⟩,⟨(R u109 Z2358 109),Z6066,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3260 u128 128),Z6980,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4672,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5489,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6354,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,Z7212,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,Z7552,(R u65 Z125 65)⟩,⟨Z1117,Z5038,Z1117,Z1117⟩,⟨(R (R u100 Z1869 100) u108 108),Z5700,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R Z2837 u103 103),Z6606,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4238,(R (R Z7696 u92 92) u128 128),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1221 8),Z5163,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨Z2997,(R Z6817 u128 128),Z2997,Z2997⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨(R u20 Z1418 20),Z5284,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2411 109),Z6102,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,Z7039,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z793 16),Z4730,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1581 93),Z5531,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z6418,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3671,Z7259,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R Z7577 u128 128),(R u65 Z232 65)⟩,⟨Z1145,Z5069,Z1145,Z1145⟩,⟨Z1962,Z5734,Z1962,Z1962⟩,⟨Z2854,Z6680,Z2854,Z2854⟩⟩,⟨⟨Z475,Z4343,Z7738,Z475⟩,⟨(R u93 Z1292 93),Z5186,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2301 45),Z5992,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z6838 u92 92) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4591 u39 39) u103 103),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1485 93),Z5306,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6152,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3458,Z7092,Z3458,Z3458⟩⟩,⟨⟨(R Z932 u84 84),Z4923,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5577,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6462,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,⟨Z3793,(R (R Z7352 u92 92) u128 128),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R Z7387 u128 128),(R u1 Z18 1)⟩,⟨Z980,(R (R Z4929 u39 39) u103 103),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5599,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),Z6476,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4124,(R Z7583 u92 92),(R u8 Z262 8)⟩,⟨Z1155,Z5090,Z1155,Z1155⟩,⟨Z1971,Z5746,Z1971,Z1971⟩,⟨Z2859,Z6696,Z2859,Z2859⟩⟩,⟨⟨Z486,Z4367,Z7784,Z486⟩,⟨Z1310,Z5213,Z1310,Z1310⟩,⟨(R u109 Z2314 109),Z6006,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),Z6876,(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩,⟨⟨(R u44 Z585 44),Z4608,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),Z5427,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6185,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7098,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7502,Z35⟩,⟨(R u20 Z1000 20),Z4977,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u100 Z1753 100),(R (R Z5631 u39 39) u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2773,(R Z6518 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4174,(R Z7635 u92 92),Z300⟩,⟨Z1190,Z5111,Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z5807,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2888 u128 128),Z6743,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z507,(R (R Z4438 u39 39) u103 103),Z507,Z507⟩,⟨(R Z1357 u92 92),Z5236,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u128 128),Z6955,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z696,(R (R Z4646 u39 39) u103 103),Z696,Z696⟩,⟨(R u29 Z1507 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z6264,Z2522,Z2522⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4050,(R Z7520 u92 92),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1848 100),(R (R Z5672 u39 39) u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2810 u39 39),Z6564,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z359 8),Z4218,Z7673,(R u8 Z359 8)⟩,⟨Z1210,Z5133,Z1210,Z1210⟩,⟨Z2182,(R (R Z5833 u39 39) u103 103),Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z6800,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,Z4498,Z542,Z542⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨(R u109 Z2363 109),Z6080,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3268,(R Z6987 u92 92),Z3268,Z3268⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4692,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1554 29),Z5499,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z6378,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R Z7227 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4091 u39 39) u103 103),Z7559,(R u65 Z130 65)⟩,⟨Z1124,Z5050,Z1124,Z1124⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2842,Z6620,Z2842,Z2842⟩⟩,⟨⟨Z406,Z4251,(R Z7708 u92 92),Z406⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5170 u39 39) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2240 u108 108),Z5964,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3028 124),Z6823,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z562,Z4534,Z562,Z562⟩,⟨(R Z1436 u60 60),(R (R Z5290 u39 39) u103 103),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2433 u103 103),Z6122,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3393,Z7056,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4908,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3710,Z7285,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7397 u128 128),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),Z4933,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2748,Z6484,Z2748,Z2748⟩⟩,⟨⟨Z282,Z4136,Z7599,Z282⟩,⟨Z1169,Z5095,Z1169,Z1169⟩,⟨Z1975,(R (R Z5789 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2866,Z6715,Z2866,Z2866⟩⟩,⟨⟨Z492,(R (R Z4390 u39 39) u103 103),(R Z7814 u128 128),Z492⟩,⟨Z1322,Z5218,Z1322,Z1322⟩,⟨(R u109 Z2318 109),Z6014,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6896,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4620,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1494 93),Z5441,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),Z6200,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,(R Z7106 u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7507,(R u1 Z45 1)⟩,⟨(R u20 Z1004 20),Z4984,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨Z2777,(R Z6528 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z343,Z4186,(R Z7641 u92 92),Z343⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨(R u109 Z2121 109),Z5816,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z6753 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z511,Z4448,Z511,Z511⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3216,Z6959,Z3216,Z3216⟩⟩,⟨⟨(R Z720 u80 80),Z4651,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z5477,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z6280,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3575,(R Z7169 u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,Z7531,(R u1 Z102 1)⟩,⟨Z1101,Z5025,Z1101,Z1101⟩,⟨(R u100 Z1856 100),(R (R Z5681 u39 39) u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2820,Z6572,Z2820,Z2820⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4223 u39 39) u103 103),(R Z7681 u128 128),(R u8 Z363 8)⟩,⟨(R u20 Z1214 20),Z5141,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2186 u108 108),Z5842,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2976 124),Z6806,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z546,Z4518,Z546,Z546⟩,⟨(R Z1409 u92 92),Z5267,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2383 45),Z6088,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3278,Z7004,Z3278,Z3278⟩⟩,⟨⟨(R u16 Z784 16),Z4704,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R Z6398 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3635,Z7233,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4095,Z7568,(R u100 Z182 100)⟩,⟨Z1134,Z5060,Z1134,Z1134⟩,⟨Z1943,(R (R Z5726 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2846,Z6656,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z4319,(R Z7723 u92 92),(R u65 Z441 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5174,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 Z2255 44),Z5978,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3032 124),(R Z6828 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z568,Z4540,Z568,Z568⟩,⟨(R u29 Z1471 29),Z5294,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6132,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3427,Z7083,Z3427,Z3427⟩⟩,⟨⟨Z883,(R (R Z4913 u39 39) u103 103),Z883,Z883⟩,⟨Z1604,(R (R Z5560 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 Z2617 113),(R Z6448 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3730,Z7323,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,Z7492,(R u65 Z26 65)⟩,⟨(R u20 Z992 20),(R (R Z4958 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨Z2757,(R Z6496 u92 92),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4156,(R Z7622 u128 128),Z292⟩,⟨Z1173,Z5100,Z1173,Z1173⟩,⟨(R u8 Z2045 8),(R (R Z5794 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2872,Z6723,Z2872,Z2872⟩⟩,⟨⟨Z499,Z4406,Z499,Z499⟩,⟨Z1329,Z5226,Z1329,Z1329⟩,⟨(R u109 Z2322 109),Z6022,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3169,Z6912,Z3169,Z3169⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4631 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z5452,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),Z6216,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,Z7112,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7511 u128 128),(R u65 Z65 65)⟩,⟨(R u20 Z1008 20),Z4993,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1789 u36 36),Z5642,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2782,Z6538,Z2782,Z2782⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4198,Z7646,(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,Z5121,Z1201,Z1201⟩,⟨(R u44 Z2150 44),(R (R Z5822 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2928 113),(R Z6768 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,Z4466,Z522,Z522⟩,⟨Z1381,Z5249,Z1381,Z1381⟩,⟨(R u45 Z2339 45),(R Z6060 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6974,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z729 16),Z4660,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1531 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R Z7204 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,Z7543,(R u65 Z116 65)⟩,⟨Z1111,(R (R Z5032 u39 39) u103 103),Z1111,Z1111⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5686 u39 39) u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2834 u103 103),Z6588,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4231,(R Z7689 u92 92),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5159,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u44 Z2198 44),Z5865,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z2986 124),Z6812,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z551,(R (R Z4523 u39 39) u103 103),Z551,Z551⟩,⟨Z1414,Z5280,Z1414,Z1414⟩,⟨(R u45 Z2395 45),Z6096,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R Z7030 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4716,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1568 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),(R Z6408 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,(R Z7243 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,Z7573,(R u65 Z221 65)⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨Z1948,(R (R Z5731 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2851,(R Z6672 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z459,Z4336,(R (R Z7729 u92 92) u128 128),Z459⟩,⟨(R u93 Z1281 93),Z5182,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),(R Z5986 u92 92),(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨Z3041,(R Z6834 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u44 Z575 44),Z4551,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1477 29),Z5302,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6146,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3454,Z7087,Z3454,Z3454⟩⟩,⟨⟨Z928,Z4919,Z928,Z928⟩,⟨(R u16 Z1626 16),(R (R Z5565 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u100 Z2660 100),Z6456,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3756,(R Z7344 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,Z7497,(R u65 Z30 65)⟩,⟨(R u20 Z996 20),Z4970,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1734 u36 36),(R (R Z5626 u39 39) u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2768,(R Z6510 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z296 u72 72),Z4164,Z7628,(R Z296 u72 72)⟩,⟨Z1181,(R (R Z5107 u39 39) u103 103),Z1181,Z1181⟩,⟨(R u100 Z2068 100),Z5798,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2879,Z6735,Z2879,Z2879⟩⟩,⟨⟨Z503,Z4418,Z503,Z503⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z6030,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3182,Z6947,Z3182,Z3182⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4636 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6248,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R Z7122 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R Z7516 u92 92),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4997,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5654,Z1811,Z1811⟩,⟨Z2786,Z6550,Z2786,Z2786⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4206,Z7661,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1205,Z5127,Z1205,Z1205⟩,⟨Z2161,(R (R Z5827 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨Z536,(R (R Z4483 u39 39) u103 103),Z536,Z536⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨(R u109 Z2359 109),Z6068,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3261 u128 128),(R Z6981 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4679,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1535 93),Z5490,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z6357 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z7215,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4086,Z7553,(R u65 Z126 65)⟩,⟨Z1118,Z5041,Z1118,Z1118⟩,⟨(R (R u100 Z1870 100) u108 108),Z5701,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R Z2838 u103 103),Z6608,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4240,(R Z7699 u92 92),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1229,(R (R Z5165 u39 39) u103 103),Z1229,Z1229⟩,⟨(R Z2236 u108 108),Z5956,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2999,(R Z6818 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z558,Z4528,Z558,Z558⟩,⟨(R u20 Z1421 20),(R (R Z5285 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2412 109),Z6108,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,Z7041,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4732,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3672,Z7260,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4117,(R Z7578 u92 92),(R u65 Z233 65)⟩,⟨Z1146,Z5071,Z1146,Z1146⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨Z2855,Z6682,Z2855,Z2855⟩⟩,⟨⟨Z478,Z4347,(R Z7740 u128 128),Z478⟩,⟨(R u93 Z1293 93),Z5188,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),Z5994,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z6862 u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4592 u39 39) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1486 93),Z5308,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6154,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3460,Z7093,Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),Z4924,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5579,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6464,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,⟨Z3794,(R Z7361 u128 128),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27671 ok27671)
