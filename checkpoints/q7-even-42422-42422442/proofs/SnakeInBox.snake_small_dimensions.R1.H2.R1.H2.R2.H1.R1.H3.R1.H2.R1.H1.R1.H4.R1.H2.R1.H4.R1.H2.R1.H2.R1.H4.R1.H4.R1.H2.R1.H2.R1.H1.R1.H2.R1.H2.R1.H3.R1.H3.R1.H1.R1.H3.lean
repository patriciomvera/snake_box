import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 1153051260133146692) (lf 57349)) (node (lf 1368227) (lf 963869282075697204) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 819750794927980590) (lf 12684992669) (lf 12684992669)) (node (lf 761939) (lf 129751768203276) (lf 761939) (lf 761939))) (node (node (lf 4899020805) (lf 3195205) (lf 4899020805) (lf 4899020805)) (node (lf 90673421238059478307651596) (lf 117658348077086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 1044920335097200652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 140751985082388) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5570224147) (lf 3375485) (lf 5570224147) (lf 5570224147)) (node (lf 7717969971) (lf 6715326495137909162008) (lf 7717969971) (lf 7717969971)) (node (lf 42336231399437) (lf 1044925283906158628) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 129755526299716) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551489900690) (lf 963853888912646168) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515577) (lf 954848888547295260) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 101164197019656) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 140751985213476) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597575) (lf 3277079) (lf 140753059381352) (lf 1597575)) (node (lf 3691372583) (lf 954875276826345507) (lf 3691372583) (lf 3691372583)) (node (lf 12819226783) (lf 7822338320538517733428) (lf 12819226783) (lf 12819226783)) (node (lf 1663131) (lf 1153022669072302092) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 112161863598126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 1071941932995690510) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 8707800033984021921814) (lf 1990887) (lf 1990887))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 783709903281045528) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121509793800333) (lf 828759098861748272) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 15571026024) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007063) (lf 900827138327379996) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543129) (lf 783713201815928862) (lf 4362543129) (lf 4362543129)) (node (lf 121510330671253) (lf 1153011673687425032) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1044953871946678310) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 3288653833) (lf 94568200896536) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 954868679756595264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 8560027918612425900046) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293049483) (lf 3391835) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510375) (lf 12214452278) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013063) (lf 792718756635082774) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778560549) (lf 17181212708) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822122132367603810436) (lf 12886237248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 6346391615862070296604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364581849158054887438) (lf 118760410406980) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958119) (lf 17181884534) (lf 1958119) (lf 1958119))) (node (node (lf 1302683) (lf 864777994370547742) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 7822284265248361283614) (lf 499739) (lf 499739)) (node (lf 119311441748167) (lf 8560117987306438590472) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716105719864) (lf 1071975470382039088) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 105563585773596) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 118757658787848) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 82473304375316) (lf 1826975) (lf 1826975))) (node (node (lf 9961448981879698046982) (lf 3244397) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 13959913552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 135251742343216) (lf 7986864231) (lf 7986864231))) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 1099005862830047336) (lf 1728595) (lf 1728595)) (node (lf 15906709713) (lf 972878685588095012) (lf 15906709713) (lf 15906709713))) (node (node (lf 34636696838159) (lf 107213927071788) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 7527136367765052981292) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 1044953869933412360) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105569) (lf 140751985377336) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 1153035867104346182) (lf 90119)) (node (lf 29140078338053) (lf 954870335600754742) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 954858784151945262) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 7231862344203410636812) (lf 778315) (lf 778315))) (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 56630687948871) (lf 698139315632504846) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214430691536) (lf 107762206408726) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 711652309242986520) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162573) (lf 140748495478820) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 114362497499206) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 711654507528044572) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 6715389548831227346974) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 14496628744) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679253) (lf 6789194543922755797030) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1335443) (lf 3391773) (lf 1153051262549065832) (lf 1335443)) (node (lf 100617059360903) (lf 963882483530252364) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 8265096207105371308084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321741) (lf 140751985016844) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3211601) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 738675560972320788) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 7527091320773662916632) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 118759068229680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 16510550134) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007049) (lf 107212853329948) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719541) (lf 7379508364282998194206) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406036) (lf 8560036922513145774088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798700558169410289718) (lf 8707908129171172032550) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 105563317338136) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620231119024) (lf 963880277192065096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826911) (lf 8560036925811680657422) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221903) (lf 109964048269376) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502125705) (lf 936833944711200790) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 14496874534) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 7084261378811794538524) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 140750642962500) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7305658340891777351716) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537050976269) (lf 954849988058832926) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455200006170) (lf 7896125284738862252062) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441649815) (lf 972885280778911752) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790460) (lf 1153051258790969392) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 698136016963354636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818524) (lf 14496727060) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 96217938911371) (lf 3244399) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 14362001486) (lf 4362477613) (lf 4362477613)) (node (lf 8560262142083443769480) (lf 15838961772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 114361557975096) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615582834823) (lf 702645109250031640) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 7822203199355556839452) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 76974940848136) (lf 14430150867) (lf 14430150867)) (node (lf 15906513073) (lf 1153022670682914852) (lf 15906513073) (lf 15906513073))) (node (node (lf 10551960982613777399822) (lf 810743601377476654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 7527172396562072010796) (lf 532541) (lf 532541)) (node (lf 119311441666201) (lf 1153049057083326472) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 1153055657374416952) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1153049061244076102) (lf 1106053)) (node (lf 125906229502117) (lf 1008911876090257472) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643))) (node (node (lf 900803497552822404) (lf 3293511) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577765) (lf 11543363628) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 747682759824424974) (lf 127008023060679) (lf 127008023060679)) (node (lf 843811) (lf 127553416003606) (lf 843811) (lf 843811))) (node (node (lf 46731190509587) (lf 112163272884259) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 6715389545532692463640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947084) (lf 891803996086911014) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 134153707094086) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 878297595318222876) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655833) (lf 774706002561171486) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 135249057988616) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 1153018272770555942) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 116561319460942) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441187619047669808) (lf 918834384776822838) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761941) (lf 91268994875406) (lf 761941) (lf 761941))) (node (node (lf 24740957888523) (lf 3539285) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060967) (lf 112162266251316) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 882790749048438804) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 108862657576996) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190661) (lf 12080021539) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859493557) (lf 864774696573861912) (lf 134702859493557) (lf 134702859493557)) (node (lf 61028331806791) (lf 1107982275759226928) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 135255500439656) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 963877533110681628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 7896017198347805163550) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1761367) (lf 6789194527430081380360) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 7674674293757002055728) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 13221666949) (lf 13221666949)) (node (lf 3825508361) (lf 116558433779736) (lf 3825508361) (lf 3825508361)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 8560117990604973473806) (lf 6376054863) (lf 6376054863))) (node (node (lf 918820095354028164) (lf 3473761) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015105872015) (lf 117660629778496) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 11007123492) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 135251071254566) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830433718279) (lf 13691805772) (lf 47830433718279) (lf 47830433718279)) (node (lf 65424767508503) (lf 7895918118056491204636) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395977) (lf 1098987171132375110) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960177) (lf 9002758795676143108132) (lf 16040960177) (lf 16040960177))) (node (node (lf 10478164998020038606860) (lf 783720896249823267) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 7674737322161552801800) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001711) (lf 8560172056890246201400) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131685) (lf 95668115193886) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377215173) (lf 738675560435449868) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025179345) (lf 135249863294996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95667109314694) (lf 3309943) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953460911) (lf 123159664394326) (lf 12953460911) (lf 12953460911)) (node (lf 7181295691) (lf 2097307) (lf 7181295691) (lf 7181295691)) (node (lf 16577847527) (lf 130854232637496) (lf 16577847527) (lf 16577847527))) (node (node (lf 118208171532435) (lf 819738698689306648) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322663) (lf 7527136358968959959068) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 6789041405042750504968) (lf 14430134419) (lf 14430134419)) (node (lf 17248690353) (lf 972886382169604132) (lf 17248690353) (lf 17248690353))) (node (node (lf 999903581552459926) (lf 107214061289518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 123709622395033) (lf 90169349013516) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 1153030369411907652) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 8707908152260916215888) (lf 1597573)) (node (lf 1026915284114751620) (lf 963880277192015939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581247) (lf 7527172400960118521908) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 1153012773467504652) (lf 1827019) (lf 1827019))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884133) (lf 98967723868206) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035937878814244998) (lf 891797947900542990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 9002749780780306956310) (lf 1990885) (lf 1990885))) (node (node (lf 46731190509573) (lf 10469531676) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864341) (lf 7822194189957278826520) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 1062940781927301158) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 127557308317776) (lf 7315742765) (lf 7315742765))) (node (node (lf 101715094462613) (lf 878301993364799516) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 6715398556030482104350) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771141) (lf 972867688592605192) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615636) (lf 8707691956389057855526) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 4630618117) (lf 4630618117)) (node (lf 3825524773) (lf 1008922871206674499) (lf 3825524773) (lf 3825524773)) (node (lf 141300197744817) (lf 8265042170506912530496) (lf 141300197744817) (lf 141300197744817)) (node (lf 761885) (lf 135249460641806) (lf 761885) (lf 761885))) (node (node (lf 42334217805837) (lf 3473751) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 123157382692916) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 1071941933398343700) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 129753378816036) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108525670533) (lf 12214255651) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460773) (lf 7822338305145354944536) (lf 134702859460773) (lf 134702859460773)) (node (lf 43435743043599) (lf 1044936279022436408) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503516619794991923246) (lf 135255903092846) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 237595) (lf 783713201077731358) (lf 237595) (lf 237595)) (node (lf 105565532897432) (lf 7822239229252087496734) (lf 105565532897432) (lf 105565532897432)) (node (lf 12617996332616565440534) (lf 1153018270757289992) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913337) (lf 972886382974910512) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 7046897713) (lf 94568469331996) (lf 7046897713) (lf 7046897713)) (node (lf 1630403) (lf 747682759421771784) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 8707908115977032499214) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 13153894427) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 14496956464) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 14227767331) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 7084324429206577840156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 140751448268880) (lf 14027432137) (lf 14027432137)) (node (lf 17248936145) (lf 8560081973902582349860) (lf 17248936145) (lf 17248936145))) (node (node (lf 990895282651873428) (lf 819749701120606252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 7822203208151649861676) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 972891877848776712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999085758) (lf 972891881070002232) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840311429) (lf 882790748511567884) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345474265) (lf 972867689397911572) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 7084252369413516525592) (lf 3691421747) (lf 3691421747)) (node (lf 1053954476615417994) (lf 882795697320525860) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 108864805060676) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 83568118751256) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 7527172387765978988572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 82472499068936) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153051262549885104) (lf 9076689887159191650340) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 319523) (lf 98961281540148) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 7527082325669036064814) (lf 12953559213) (lf 12953559213)) (node (lf 977398781112287384) (lf 107761535320076) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3449251) (lf 1044953873959944260) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 1153055658179723332) (lf 90117)) (node (lf 1400995) (lf 1008905279020490804) (lf 1400995) (lf 1400995)) (node (lf 864795044384964764) (lf 7527136368864564609070) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761931) (lf 135249326424076) (lf 761931) (lf 761931))) (node (node (lf 4899151881) (lf 3227973) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 123155906297886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670172895966150788) (lf 1062934733606715404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 8707908119275567382548) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 7084261376612771282968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928551710733) (lf 1062939682415673380) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 134153572876356) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026202252887867526) (lf 963853888912908312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558581) (lf 963856087936253980) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 107761266884616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1108019665060905138) (lf 8707908128071660404772) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1204363) (lf 3424537) (lf 140753327816812) (lf 1204363)) (node (lf 30239724199943) (lf 954875276826345539) (lf 30239724199943) (lf 30239724199943)) (node (lf 1564847) (lf 7896125296833490157620) (lf 1564847) (lf 1564847)) (node (lf 999920077649821850) (lf 972885281047347212) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 11677581358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 140747018035214) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 140751985098774) (lf 1892547) (lf 1892547))) (node (node (lf 117108257235091) (lf 11543085091) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 6715425574329711493144) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 882802294390292528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 15839461484) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094446217) (lf 918820090991370268) (lf 101715094446217) (lf 101715094446217)) (node (lf 532537) (lf 7822203200455068467230) (lf 532537) (lf 532537)) (node (lf 134704470204565) (lf 6494001586253917896712) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 1062968270456193062) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 7046832167) (lf 95667712540696) (lf 7046832167) (lf 7046832167)) (node (lf 9445602264933595545776) (lf 963875879145553984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832803997) (lf 8781388847497343172622) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093899) (lf 3440987) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015240155303) (lf 116560447045686) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 828747553654112278) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 96768163708966) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957885309074) (lf 12885450816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 6420178592157042720796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929465358) (lf 1044942876092203076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 6494001601647080685604) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269907) (lf 918821190502735902) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 7822320294045380313118) (lf 516147) (lf 516147)) (node (lf 119311441748119) (lf 8707691939896383438856) (lf 119311441748119) (lf 119311441748119)) (node (lf 206715971502136) (lf 140751985311792) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 109961632350236) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 1044920334828765192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 9002686729286012026900) (lf 1843297) (lf 1843297))) (node (node (lf 9961593097067773902854) (lf 3309933) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288719405) (lf 117661435084876) (lf 3288719405) (lf 3288719405)) (node (lf 7969930299079227113608) (lf 1769499) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 17181311024) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 6715398554930970476572) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 1108013062084804712) (lf 5839167571) (lf 5839167571)) (node (lf 15906709681) (lf 8560118002699601379364) (lf 15906709681) (lf 15906709681))) (node (node (lf 10551816850382935736334) (lf 954870334929666092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 864785691690139692) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764505) (lf 1062968268442927112) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105537) (lf 8707908139066776682552) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155659) (lf 3391755) (lf 1044953874094161990) (lf 155659)) (node (lf 55528894341157) (lf 105558351282211) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 963865983540903982) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 7305649320498383061004) (lf 680011) (lf 680011))) (node (node (lf 83572078723204) (lf 3162439) (lf 83572078723204) (lf 83572078723204)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834057990151) (lf 698140415144149006) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 108861718052886) (lf 843877) (lf 843877))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 7822131139562495524888) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 792724804284579878) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 14497136710) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 878288799225069596) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 7084324430306089467934) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771155) (lf 127552476479496) (lf 134704738771155) (lf 134704738771155)) (node (lf 958565) (lf 972874287675736102) (lf 958565) (lf 958565)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1008918473160097859) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 7527136373262611120182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794717) (lf 8707908114877520871436) (lf 794717) (lf 794717))) (node (node (lf 13624500363) (lf 3244369) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 100067638165556) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259986953) (lf 747682760227078164) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 96768029491236) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657349) (lf 11678277678) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573477) (lf 7822239225953552613400) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854107422429315212) (lf 1044931880975925296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 2097368) (lf 15906480301) (lf 15906480301))) (node (node (lf 828746454143238280) (lf 954848888547205148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 7527082316872943042590) (lf 101717107974297) (lf 101717107974297)) (node (lf 9002984002601856041108) (lf 8707610875103090622472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 1153049059096592422) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 11074117765) (lf 11074117765)) (node (lf 3825606693) (lf 109961363914776) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620096901296) (lf 1008916274136858696) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338135) (lf 1153012773601722382) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835717) (lf 3375457) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 112163071557696) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 1044920335768289302) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 13690830883) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 7526983236581629083676) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523156041) (lf 936857584546742342) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960233) (lf 972868789983297572) (lf 16040960233) (lf 16040960233))) (node (node (lf 51129237020685) (lf 954870333990141982) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 954849988058923038) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 8560172030501967134728) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994659388) (lf 1153052358302613552) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 698139315498287116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 127553281785876) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381430828) (lf 15033172046) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8560262142083443753096) (lf 15973179502) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 14497022008) (lf 16577798375) (lf 16577798375))) (node (node (lf 118207768879239) (lf 878287699444989976) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 7895990175650529263644) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309199059) (lf 1152998479547695112) (lf 16309199059) (lf 16309199059)) (node (lf 17248886993) (lf 7305793448880598712356) (lf 17248886993) (lf 17248886993))) (node (node (lf 86441664369572064459407374) (lf 918829992434565166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 900814488709169196) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493385) (lf 9003074032256896827400) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 7674737355146901635140) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1044953874765250640) (lf 1138821)) (node (lf 125906229436549) (lf 918844280247222307) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 7822284277342989189172) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 8781388846397831544844) (lf 1810635) (lf 1810635))) (node (node (lf 109961364447366) (lf 3342663) (lf 109961364447366) (lf 109961364447366)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 792718756098211854) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 129752439291926) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004497941) (lf 10201096216) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 7084324427007554584600) (lf 1482805) (lf 1482805)) (node (lf 100344827939107644646129676) (lf 936839992360697894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469458493610) (lf 135253218738246) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1261038683667218452) (lf 810733699330375708) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 466999) (lf 7822194193255813709854) (lf 466999) (lf 466999)) (node (lf 121510599237829) (lf 17180983304) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852433461) (lf 7674674288259443916838) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 117653516173379) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187618913452080) (lf 7822338321638029361206) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820701) (lf 101164599672846) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3359063) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060943) (lf 12080234548) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874249) (lf 891797948303196180) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235077) (lf 12080930868) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 7822284261949826400280) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523106831) (lf 882806692436803640) (lf 44535523106831) (lf 44535523106831)) (node (lf 61029808201775) (lf 17181769832) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 972878684850667656) (lf 1008892084880957468) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532897460) (lf 7084369466302363254814) (lf 105565532897460) (lf 105565532897460)) (node (lf 47834326425623) (lf 972874285662470152) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 8560118009296671146032) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 7046897701) (lf 117657945423896) (lf 7046897701) (lf 7046897701)) (node (lf 614467) (lf 698136016694919176) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 1153030365788028942) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891447050372) (lf 3490145) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458746023) (lf 123158187999296) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 11141341222) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 17181229094) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 1335374) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 6420241642551826022428) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396644407632502292552) (lf 1044949473161969744) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248936169) (lf 1153012775078117412) (lf 17248936169) (lf 17248936169))) (node (node (lf 85837127663780156267462668) (lf 783720904101576748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 6715398563727063498796) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 972886380290555912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001695) (lf 1153029269094957112) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 98966650126366) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111478853765) (lf 747682759690207244) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490649) (lf 17181081620) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95668115988618) (lf 3375481) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953460909) (lf 5829873772398985314328) (lf 12953460909) (lf 12953460909)) (node (lf 15772262603) (lf 747687708499165220) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 134152767569976) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782145171) (lf 819738699561877528) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 864776895597117468) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 8559928836122088685576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153052362330144944) (lf 8560181053094384680996) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 999903581552459918) (lf 954870335063883822) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499757) (lf 954857684640317484) (lf 499757) (lf 499757)) (node (lf 1008925627905638600) (lf 91268860657676) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293443) (lf 972891881875308612) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 9003074071839315427408) (lf 1138823)) (node (lf 1026919682161262724) (lf 112155421147171) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 900818886755680308) (lf 12819292335) (lf 12819292335)) (node (lf 1826971) (lf 972874285930905612) (lf 1826971) (lf 1826971))) (node (node (lf 5033271307) (lf 3440973) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 100067235512366) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 936833944174329870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 9076536757075279380502) (lf 1876163) (lf 1876163))) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 7895981166252251250712) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510062301381) (lf 1071947981182058534) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 129756331606096) (lf 7315693645) (lf 7315693645))) (node (node (lf 119307280507029) (lf 864776894858919964) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 7084333437505344225310) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 8560027915313891016712) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615604) (lf 1153022670817132582) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 2483200005) (lf 2483200005)) (node (lf 2617548809) (lf 1008922877850550356) (lf 2617548809) (lf 2617548809)) (node (lf 106115557171377) (lf 918839882334961728) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305045) (lf 17181032462) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797112474035109892) (lf 3490135) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 91276186993368266130636814) (lf 105565330604086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125765) (lf 10403102742) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 130852890460196) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 7896125281440327368728) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197523471) (lf 1071957876786708536) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648378493358686254) (lf 17181818990) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 253979) (lf 810734797835231262) (lf 253979) (lf 253979)) (node (lf 105565532881048) (lf 8264961087021922041886) (lf 105565532881048) (lf 105565532881048)) (node (lf 12618104422856248672278) (lf 7231952413996934955016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986815033) (lf 8560226095687728234544) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 7046832137) (lf 95667980976156) (lf 7046832137) (lf 7046832137)) (node (lf 1663171) (lf 792718755695558664) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 9003056021156922195982) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603750411) (lf 3195235) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 117661166649416) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013001) (lf 13154607172) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 127555160834096) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517438318590189256710) (lf 14228414548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 7527046286976412385308) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206733) (lf 127557845606504) (lf 15101206733) (lf 15101206733)) (node (lf 17248936113) (lf 9002803831672416895012) (lf 17248936113) (lf 17248936113))) (node (node (lf 990895282651873420) (lf 918828892922937388) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061472918) (lf 8560226073697495678984) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753998954686) (lf 8560226100085774745656) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 112160789856286) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 891797947766325260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474257) (lf 8560027921910960783380) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 7895909108658213191704) (lf 3557187603) (lf 3557187603)) (node (lf 1679437) (lf 891802890870751259) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 114362363281476) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145159) (lf 107212584894488) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 918820091125661724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 90169080578056) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913395) (lf 1044953871812460580) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 954862087988478004) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 810743595673223214) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627905540248) (lf 114358605185036) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 1062968272469459012) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 972891882009526342) (lf 155653)) (node (lf 1466531) (lf 100060793167926) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 918829986730311726) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 17181016076) (lf 761883) (lf 761883))) (node (node (lf 9740205143286557491204) (lf 3260741) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 95669054717996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 1071941932861472780) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 90170020102166) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 7379409281792660979736) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162629) (lf 1071946881670430756) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 135253084520516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551489900678) (lf 1008889885857701912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 6420241643651337650206) (lf 3825655861) (lf 3825655861)) (node (lf 12544308434414017740820) (lf 108860778528776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1153049058962374692) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 3522841) (lf 140753864687732) (lf 1335435)) (node (lf 56628540203047) (lf 954875284275494988) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564831) (lf 963869282075787316) (lf 1564831) (lf 1564831)) (node (lf 1810525) (lf 972891878117212172) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 116559910174766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 698140415546802196) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 8707908120375079010326) (lf 1892515) (lf 1892515))) (node (node (lf 99516339626131) (lf 11544059948) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 7084360455804573614104) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 891809493645049904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 15973679214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307280490633) (lf 918841536836894748) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 7895990176750040891422) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406084) (lf 6789149491433807593480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 1071975469710950438) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 3825524745) (lf 98966247473176) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231151800) (lf 8265096213702441074752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832738461) (lf 1153011674090078222) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835723) (lf 3490139) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 117659958689846) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 882790749182656534) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 13087801408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 6641539521041959993372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929432590) (lf 1071964473856475204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958063) (lf 6789149506826970382372) (lf 1958063) (lf 1958063))) (node (node (lf 1269899) (lf 918841536971112478) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 918821190637289502) (lf 516123) (lf 516123)) (node (lf 122610110881943) (lf 7305793433487435923464) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852630077) (lf 8707908134668730171440) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 1071941932593037320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348688) (lf 90169885884436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 123158993305676) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 1769627) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 107764488110136) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 7527055294175667142684) (lf 135802505339063) (lf 135802505339063)) (node (lf 7718232147) (lf 1071986464089030764) (lf 7718232147) (lf 7718232147)) (node (lf 17248919761) (lf 8781478931584518651940) (lf 17248919761) (lf 17248919761))) (node (node (lf 10551960965571011592206) (lf 963877534184423468) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 140751984984072) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 1153049060304551992) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 1098997069622706246) (lf 286739)) (node (lf 88255274414894044026257412) (lf 105558351306816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955020955674) (lf 972867688861040652) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 900803497552822404) (lf 3211591) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 109962706092076) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217785703672605851654) (lf 10403037198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 114359276273686) (lf 942181) (lf 942181))) (node (node (lf 15944596496403) (lf 3539325) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 8264852997332330070040) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947140) (lf 828753601303609382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 127556637229126) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301653) (lf 878296495806578716) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 7379472335485979164702) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307530389) (lf 129751499767816) (lf 119311307530389) (lf 119311307530389)) (node (lf 958549) (lf 8560081975002093977638) (lf 958549) (lf 958549)))) (node (node (node (lf 872488965) (lf 3473693) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 1008918479804039244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047702584) (lf 864791189248278582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321693) (lf 1153049057351761932) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 105565196386356) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 792718756500865044) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 101166076067876) (lf 1990819) (lf 1990819))) (node (node (lf 99516339658901) (lf 11677491246) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 8264961083723387158552) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 1062946279485440048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 129757942218856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 972861642219094152) (lf 954870333855924252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 810734799580200990) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 9002758780282980319240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1153052357631524902) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 112160387203096) (lf 3288637449) (lf 3288637449)) (node (lf 1597507) (lf 8265096218100487585864) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 972874286065123342) (lf 6510338127) (lf 6510338127))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 12885540928) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013061) (lf 1071941933532561430) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 13691543628) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 711654508266242076) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412365) (lf 1044943975603830854) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936173) (lf 8560036937906308562980) (lf 17248936173) (lf 17248936173))) (node (node (lf 10478020865789331144716) (lf 963857187447791646) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 963857187447881758) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 8707745983091911983112) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914457788476) (lf 1153055656837546032) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 698140415009931276) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818512) (lf 129752305074196) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 783713206178758790) (lf 3482023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663051) (lf 16375832692) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 127555697705016) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782161559) (lf 711652308504789016) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 7084360458003596869660) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 6051171642093026263048) (lf 14295916691) (lf 14295916691)) (node (lf 17248886961) (lf 972885282657959972) (lf 17248886961) (lf 17248886961))) (node (node (lf 855771350710796430) (lf 918841538044854318) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074909) (lf 918828887218683948) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493337) (lf 1153051256106614792) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 972886384317087812) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1062968273274765392) (lf 1204357)) (node (lf 810742502000967812) (lf 918844288233209928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 1810587) (lf 9002749775282748817420) (lf 1810587) (lf 1810587))) (node (node (lf 109961364447364) (lf 3457353) (lf 109961364447364) (lf 109961364447364)) (node (lf 130304007577741) (lf 117659287601196) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 828747553117241358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 135249997512726) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082885) (lf 118758397141030) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 17181491270) (lf 1941613) (lf 1941613))) (node (node (lf 1261038683667218440) (lf 878300893853155356) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825655833) (lf 7895981169550786134046) (lf 3825655833) (lf 3825655833)) (node (lf 134705007239381) (lf 6125057697579801018376) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706483601589) (lf 972878685722312742) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 117660831105102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 954863182198456374) (lf 106115691389105) (lf 106115691389105)) (node (lf 761933) (lf 107761669537806) (lf 761933) (lf 761933))) (node (node (lf 24740957888517) (lf 3408215) (lf 24740957888517) (lf 24740957888517)) (node (lf 25841409253391) (lf 116560312827956) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101532530700077023300) (lf 936833944576983060) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315726437) (lf 14496858148) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 900803493592891416) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232238784527) (lf 891813891691561016) (lf 52232238784527) (lf 52232238784527)) (node (lf 1648378493627318350) (lf 135255768875116) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 972878684850651272) (lf 774708756708950046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 7527091324072197799966) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426780905495) (lf 8560081958509419560968) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 9002839867066505691184) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 123155503644696) (lf 7046733833) (lf 7046733833)) (node (lf 680003) (lf 10402988040) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 1153035863346249742) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453707914) (lf 3514795) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384938639) (lf 112163608428616) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 11812429872) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 101166881374256) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836371463) (lf 639043) (lf 47830836371463) (lf 47830836371463)) (node (lf 93694038668630720082395158) (lf 6641602571436743295004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1513254010252525640) (lf 1071971070926241872) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040927441) (lf 6789194542823244169252) (lf 16040927441) (lf 16040927441))) (node (node (lf 846763051944411276) (lf 878297596391964716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 7527055302971760164908) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 8560181037701221892104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001663) (lf 8560181064089500958776) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 100066161770526) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 792718755963994124) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490641) (lf 7231862348601457147924) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95668115988614) (lf 3408249) (lf 95668115988614) (lf 95668115988614)) (node (lf 105564995961004) (lf 6346382606463792283672) (lf 105564995961004) (lf 105564995961004)) (node (lf 13758980235) (lf 792723704772952100) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 135252279214136) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488007) (lf 878307490654584856) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7822284264148849655836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 1071986469257216176) (lf 8781541981979301953572) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 8191210140077751713934) (lf 878307492533633076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499741) (lf 963864884029276204) (lf 499741) (lf 499741)) (node (lf 8265118743802991411352) (lf 96766418878476) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326211) (lf 8560226106682844512324) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1153055658985029712) (lf 1204359)) (node (lf 8412526040113556504708) (lf 112155421147203) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7822320306140008218676) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 9002803818478277361676) (lf 1728715) (lf 1728715))) (node (node (lf 5033287691) (lf 3457357) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 105564793733166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 1044920335231418382) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 1153012774138593302) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 7379481339386699038744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 1098969578946330662) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 135253889826896) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462601) (lf 878307490923020316) (lf 101715094462601) (lf 101715094462601)) (node (lf 466997) (lf 7379481342685233922078) (lf 466997) (lf 466997)) (node (lf 134704738771093) (lf 8707601867903835865096) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416484532) (lf 8560226090190170095654) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 4630683653) (lf 4630683653)) (node (lf 7046750245) (lf 85772107743256) (lf 7046750245) (lf 7046750245)) (node (lf 141300197728441) (lf 7822338327135587500096) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101305037) (lf 6125057700878335901710) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797121270128132100) (lf 3539287) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 109963377180726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 738675561106538518) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 134151425392676) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 963853888912998424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465414) (lf 891820488761327684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958123) (lf 135256305746036) (lf 1958123) (lf 1958123))) (node (node (lf 221195) (lf 878300893987373086) (lf 221195) (lf 221195)) (node (lf 516157) (lf 7527136360068471586846) (lf 516157) (lf 516157)) (node (lf 12618104419007622332438) (lf 7305739390291907379208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852597305) (lf 1044953872617766960) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 7046897673) (lf 98966515908636) (lf 7046897673) (lf 7046897673)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 1153049057485979662) (lf 1827031) (lf 1827031))) (node (node (lf 43432789794823) (lf 3309923) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959783715651726) (lf 123158724870216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035209) (lf 13288128539) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 129754184122416) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546404981246148614) (lf 14227767363) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 774704903049543708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 17181638811) (lf 15101206729) (lf 15101206729)) (node (lf 16040730801) (lf 1153018272636338212) (lf 16040730801) (lf 16040730801))) (node (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 7822230229749414133804) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 8707800026287440527368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753462083774) (lf 1153035866164822072) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 10603839518) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 936833944040112140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441489) (lf 8707800032884510294036) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 7717953587) (lf 6346391613663047041048) (lf 7717953587) (lf 7717953587)) (node (lf 44535388921925) (lf 891802896575283236) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 14497120324) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 954846689523949592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 7822338307344378200092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1062968270321975332) (lf 16577896691) (lf 16577896691))) (node (node (lf 417827) (lf 954862082686738484) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7896017207143898185774) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627771322520) (lf 14496661516) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3514795) (lf 140751985475652) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 8560226107782356140102) (lf 286725)) (node (lf 3557138469) (lf 954863182198366262) (lf 3557138469) (lf 3557138469)) (node (lf 4362592311) (lf 7822338317239982850094) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 6125057699778824273932) (lf 778323) (lf 778323))) (node (node (lf 110511187370119) (lf 3293509) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834058006599) (lf 1098963530625744908) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564909264) (lf 101165136543766) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 7526983234382605828120) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 1107975678689460260) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 17181474884) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 1008913529116033048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262509764628) (lf 114358336749576) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958579) (lf 1153055656032239652) (lf 958579) (lf 958579)))) (node (node (node (lf 1597579) (lf 3375389) (lf 8781713156148537688168) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7896161325630509187124) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 1062968268711362572) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3178833) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 117659421818926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 9932333076) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 1153056754604359702) (lf 1990891) (lf 1990891))) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025331) (lf 7084369463003828371480) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707800064226900869260) (lf 936845489918836784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 16376332404) (lf 15906676941) (lf 15906676941))) (node (node (lf 119309428007061) (lf 85767142006812) (lf 119309428007061) (lf 119309428007061)) (node (lf 466969) (lf 8264925058224903012382) (lf 466969) (lf 466969)) (node (lf 8117540287063797563540) (lf 972868788104249352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 140751985229862) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 7046897703) (lf 100065759117336) (lf 7046897703) (lf 7046897703)) (node (lf 1153027620231151792) (lf 7822338331533634011208) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1008927826794610844) (lf 972868788506902542) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 95118293049477) (lf 3539291) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 123157516910646) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906183) (lf 891797948437413910) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 114360350015526) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 6715326497336932417564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 100949364644899552838074382) (lf 1107993270875504708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 7231871364596804927524) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 86866653634590) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 7822338308443889827870) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 7674728314962298044424) (lf 135804250415303) (lf 135804250415303)) (node (lf 208914994790492) (lf 1153049059767681072) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 10469621788) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 140747891343368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 101165002326036) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9961593105864873598982) (lf 3211631) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477615) (lf 14227767374) (lf 4362477615) (lf 4362477615)) (node (lf 8560262138234951729288) (lf 15570526312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 108863999754296) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 783712102304301084) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 1099009161364930670) (lf 5839151123) (lf 5839151123)) (node (lf 17248919729) (lf 9002839860469435924516) (lf 17248919729) (lf 17248919729))) (node (node (lf 10551960982613777399830) (lf 810743593928343587) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 7896071249239915102252) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509721) (lf 8707908112678497615880) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248821441) (lf 1153051259327840312) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 140751985492038) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 8560027917512914272268) (lf 1827037) (lf 1827037))) (node (node (lf 109960357789828) (lf 3227975) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 738675560569667598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827427) (lf 14496743446) (lf 827427) (lf 827427))) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308920467) (lf 6420241640352802766872) (lf 16308920467) (lf 16308920467)) (node (lf 100344237589254090412032012) (lf 882796796832153638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 129755660517446) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301641) (lf 783715955829489692) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 7527046288075924013086) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319301) (lf 134149546344456) (lf 134704470319301) (lf 134704470319301)) (node (lf 958517) (lf 9002803832771928522790) (lf 958517) (lf 958517)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 116553870327875) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187619047702576) (lf 8265006136212335362102) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 90169483231246) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 109963242962996) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 828747553519894548) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 107763145932836) (lf 1597603) (lf 1597603))) (node (node (lf 117108525703317) (lf 13087653934) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 7527136356769936703512) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523139599) (lf 1071953478740197424) (lf 44535523139599) (lf 44535523139599)) (node (lf 1067481769849749676) (lf 134155988795496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850667668) (lf 963856087936163868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 7822230222052832739358) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002018649834291348) (lf 1153012773199069192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 1153055656166457382) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 7046832165) (lf 10201186328) (lf 7046832165) (lf 7046832165)) (node (lf 565315) (lf 963882476215320652) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 1153018271159943182) (lf 6510338079) (lf 6510338079))) (node (node (lf 774704907278172292) (lf 3440993) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971407) (lf 116561118134336) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 1098963531296833558) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 134151559610406) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 13690830915) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 7822131141761518780444) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 1071965573368102982) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960209) (lf 8707610890496253411364) (lf 16040960209) (lf 16040960209))) (node (node (lf 10478164998020038606868) (lf 1008893184392585246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 8265105202209998159902) (lf 1548459) (lf 1548459)) (node (lf 135804653068487) (lf 1153029265873731592) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711431637323710524) (lf 7305793459875714990136) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 10403020812) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556802128) (lf 134150351650836) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 86871016292486) (lf 3252619) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (node (lf 5302231115) (lf 16510050422) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 129754720993336) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615985488019) (lf 774708756306296856) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 7527082315773431414812) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 6124958618387998687240) (lf 16309215443) (lf 16309215443)) (node (lf 15638077617) (lf 8560172045895129923620) (lf 15638077617) (lf 15638077617))) (node (node (lf 999886538786652302) (lf 95668451000366) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499765) (lf 7822338316140471222316) (lf 499765) (lf 499765)) (node (lf 119311307448473) (lf 6051198665889813790732) (lf 119311307448473) (lf 119311307448473)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1108004269548552272) (lf 1335429)) (node (lf 1026919682631049378) (lf 109956397858883) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 1827027) (lf 1153011673955860492) (lf 1827027) (lf 1827027))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 963880284776317062) (lf 882790748645785614) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 17181098006) (lf 1925349) (lf 1925349))) (node (node (lf 46732801155093) (lf 10940022812) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 774702704026288152) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082829) (lf 1044926383417786406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 14497218640) (lf 7315742797) (lf 7315742797))) (node (node (lf 84122774184073) (lf 819740898585133084) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 6641611579735509680158) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510599237781) (lf 6789140484234552836104) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705544077493) (lf 8560118003799113007142) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 2483134469) (lf 2483134469)) (node (lf 3288653861) (lf 963886874261880899) (lf 3288653861) (lf 3288653861)) (node (lf 141300197744825) (lf 8265105215404137693238) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241755165) (lf 14496677902) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143932933) (lf 3424599) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637770711055) (lf 117659824472116) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101424440460528091144) (lf 1044920335634071572) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047258181) (lf 127554355527716) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 918817892102406168) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806735) (lf 936849887965347896) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318318) (lf 17181802604) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1269787) (lf 878296495940796446) (lf 1269787) (lf 1269787)) (node (lf 101717040857240) (lf 819741998834958366) (lf 101717040857240) (lf 101717040857240)) (node (lf 12618104422856248672326) (lf 9002803816279254106120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913385) (lf 972885283463266352) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 3825606665) (lf 86871887822876) (lf 3825606665) (lf 3825606665)) (node (lf 1614019) (lf 738675560167014408) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 1071975468100337678) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707908) (lf 3539297) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010555477762724118670) (lf 13422411848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 12349300792) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 107763951239216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47832447049751) (lf 1597518) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 6715389547731715719196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 1107999867945271376) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927409) (lf 972874287541518372) (lf 16040927409) (lf 16040927409))) (node (node (lf 990878240020267148) (lf 810742501865848876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 783720898397323308) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571222) (lf 1153030365385375752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999085790) (lf 9002902921859335503928) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 105563719991326) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 828747552983023628) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961617) (lf 7305649324896429572116) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783713206178758790) (lf 3424633) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 6715317487938654404632) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 828752501791981604) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 17181376568) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532423) (lf 918841536568459288) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 7896071240443822080028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 972858892499451912) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153052362329948336) (lf 9002902910864219226148) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 303139) (lf 918841538447507508) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7379508373079091216430) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905638552) (lf 101164465455116) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3416479) (lf 8707800059272789360708) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 1062977069904658536) (lf 1335431)) (node (lf 1368103) (lf 112163272900684) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 918833285265195060) (lf 1564855) (lf 1564855)) (node (lf 1728667) (lf 1153018271025725452) (lf 1728667) (lf 1728667))) (node (node (lf 80396297311661228071944203) (lf 3490125) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709976289488486564) (lf 109962840309806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 1062934733740933134) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 7231952421693516349462) (lf 1925351) (lf 1925351))) (node (node (lf 86321931657363) (lf 10603749406) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337364) (lf 7527055291976643887128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 1107976778201088038) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 17181573200) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307280507017) (lf 900805692213452828) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639449) (lf 7527055295275178770462) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 9002749773083725561864) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705476960436) (lf 8707800042780114944038) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 3825606695) (lf 86871619387416) (lf 3825606695) (lf 3825606695)) (node (lf 141300197695665) (lf 7896125303430559924288) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304989) (lf 6789140487533087719438) (lf 15101304989) (lf 15101304989))) (node (node (lf 9887797121271134789636) (lf 3359067) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 91277957943850287122169870) (lf 112162400469046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 747682760361295894) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 135250937036836) (lf 7852564517) (lf 7852564517))) (node (node (lf 6641530511650192507012) (lf 12885426211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 8265105198911463276568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 936856485035114564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 17181868148) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286299) (lf 878301993499017246) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 864777995108745246) (lf 499763) (lf 499763)) (node (lf 12618104422856248573974) (lf 972878683709046792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716105818168) (lf 1062968271127281712) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 936833943771676680) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1153052356020912142) (lf 14967038111) (lf 14967038111))) (node (node (lf 43433863667727) (lf 3195245) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 13690847308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 134152230699056) (lf 7047274535) (lf 7047274535))) (node (node (lf 87421443301523) (lf 14228676692) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 7822194192156302082076) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 1071984265065775208) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248919785) (lf 7305739405685070168100) (lf 17248919785) (lf 17248919785))) (node (node (lf 1302559) (lf 94568939372588) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 7822239236948668891180) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622509781) (lf 1153035862943596552) (lf 123709622509781) (lf 123709622509781)) (node (lf 135255903944894) (lf 1044953873154637880) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 116558836432926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 118757658820620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191888) (lf 1153035863748902932) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 6420178589958019465240) (lf 3691405331) (lf 3691405331)) (node (lf 59928551710789) (lf 118758262923300) (lf 59928551710789) (lf 59928551710789)) (node (lf 860233) (lf 127556503011396) (lf 860233) (lf 860233))) (node (node (lf 7895918115861830975622) (lf 954870333587488792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 7896125283639350624284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 96766150443016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 1071975469576732708) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351843) (lf 954870335466537012) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 7527091332868290822190) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 127552744914956) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 1153049061109858372) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p29754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c0198468a307115c8c15189905220d2891d1231101460e028918290171bbc2cf409f9016027a8c3c753230b109433087daa307134c24051818352024a30bc4250cc207c2149c293050e0f7a2edd09711191716008801d0b3b167419b81448b8717142e186228bb3176430b85daa2ff01ec858517d8bc645ee2b485d6a2f31df436886b0a2331b442cc911881eb115c07a51078dca16d4247437d833e441a1bdc37b07a60df28bbc041228945d63628704a2e71e64184879c903323bc40c48eb802a00440be449588b21252410c8eb104145c626f8092868f01d424c4343868e0f341a1516f8c76195c340509580f642528b6c1670cbe175a8b5c12f0c8616a28b4c5c70929459e20f87da830b0104045801b01a506060c2801d030145968b291671d6e0944776516784aa097475651659b1636041298d7a9ce73cfc760831b1ce5458e0ff804b04294586205864f21e1457e1d383a316491e7e31d85eb0d011e763cf86990f39411e01180c3208d45762ab863d0a5921264768848a2b7098415f51598daa08728abc5910c45455605080cea2a71df43cd51518efa1b443cd41f387a20f2c32d81f2a29f0d941b083dea29b106c1ba514b820605fa8a4c7e10d0d451e384872ea28b028406951438fc6111a88ac3c9222a2402831c1c120c6188a89ec127227908d637c8234a2831f94343513f81e2099405082a48d130fe420c84468d0f1a24307868690df0f2443e886e90c723e443145a388ae1b4424186430b4610ca89ec6430865076e0df81daa27702840685139838a06fc06851378ad61e0a89ac0a101dd44ce1018265005544c600f86b0a25f1b9c896c451091944ae18283dea253080437a86b0820f041c2e18572a24f1bd40368230a24b1e3c3c68ab4a24723fc402485391de214a890c5890c45222e44588fd1005447e00e802301dd44762bf911b920e22be47c88aea233115c26a80470901445e358877f0c45445648788669207102421547f792061fdc889c8cd0cd144461f3842c91ef241c3df87f98ff223da887c44f08cd443647e888aa217442c8868ecb046e3ada886c24f04863aa2885ceab1db608f476151098c2a1884292510780d60232882c44f0d6e12b4233510382060502880c1670cbe07d206bc661084a1f7206ac0d50026035a46cc41d11b143c68788668a1ff19042368524a1fb19743d987daa1f71f641b482dea1f306ec207814d03cd43de0dd841101be07a280bc409202d43d61f9871d0f9943ce33590f1885e43be46988d510f107c60e081f0a1db19643f290eb88321f72225c5bb0293423441b414385e21dca005c143002a0522002c00b000a141c05d444983fe011436983350435025622583cb0891024e04a801101251fbe028847c8fdb003c3f787eca1d31c3427c50e7814a145c069449d80f21272411c8f91045127622c85d10dee1272872c4230fbd438e363847a8b3f08041b382328b1f163c2cf8622a1c308043778230a1bf029c16580eca1bb0c341ef50db8c8214a286cc0510289405e1f4842e9fb33f6480987bb202d435e22b81ff00a600aa86ac5690c45434e25e90ca91cb23f44724ca19942188a868c6d500a611fa443c8c9110d433e3be87b4a19b130c865c6ed219102b60e280ac85830b0c16083de892f116424b50c988b2126285fc6f30df60b62858c459217d20ce8588832a18f14fc862c7fb1071430e11a86f521831be43ef50bf8df6126285ec6f9046542ee082817ca173040c0be50b78aae1a02417c63f105d42d620081d8a1671934316853f114319ac45090b1921e232a857c139024e00aa856c123026600aa855c26305b9076632181d8a15319042d350a788b21272852c4590df61272851c2010df608d2850c3fb088d427e2b485aca13b220c408c8ef1021422e0df908aa137243c4505099823a221440ec8eb1039238647788e090bb1df43cc47ff8ffe217284bc8ff1101425637d8232a127238447788829167243c45948a5905223323fdc7fb1149211e4828846a12340e4466508f9166243c48048bb91aa22ea846c7f9116d422e1fd81daa113221c464883ea05f1914817508790b623e441550858382071407750838f1e0fbc3e5508184c60b6283fc7fd121541f6057871520e941ee81c906f87da41ba83cc0c903b541de101820507bd41d613182a2a0e71edc7905071847a3afa400c80110be0d62837c6390f1e1f2a836c407208941ae827842ca0d321d4414c9051051419e827842aa0cb03ac0f95063820e07c242cc90510b1418622d845d0c45417e28b8622a0bb158c2c1505b8ac616ea82cc3931dd5415e08587850b514156182905384c60ff41ef5051837218e40e747c987321e3c21587c9209f40e443a504d8b761584311504b87fe04b4219504995ae037c53c504783b6075c1ff8144a08b0be41ac50438c721f2a820c135036923660e0816503e103d6368848081e703cc00d80f490f71ffc43d47eb8fd62364349484f91da213a426c90f109940fe081802aa07b07040f9503b8ad216a281cc905120540de4399035921e20ca41dc8d5107540ce05782a2a0630fdc220502f837e0334417c40103b51ff63fe882e83b306fc09781d8a05b1a9c34f81c103e2059c0b287b4886706fc0ec443188660ef4218502b837218b41f381ce8cdf06ec327840b03cd19b633785ff0cd9) (ReplayFast.packedGroup 6 0x41e620b81eca0db0c1c084505580da023a7bbcab307322b32482c9051ec63d141218f5481c303847174e9b8c8a075a070ceb301c23a6c15b91d315ad3dd68bc90c29edf1a2c8874e9b856e3ac42508eae9d0b190473bc5a719f7187429241ef8cc207ba47cc03921861b7482a48ed80da23fa45bc8ab1105038671780e11d660adc75a81a5035244641a18eb10a66306c7568e6506323af229ac65b03dd0dee03081f91cca37c474280fb006a025c3f6434f9ec23dec1238f4a856f01bc24b40e19c5e14d40708eb3069e01bc0368eb5034a06a488c91910dd21bac15b434f808e023a15bc37b06863ab4754834f056e14cc560434f9cee3dd47bb8537069d14d6759907900de41b2056c4f5015914be67e8622869f0c6455942b7869a0d3c74d41cb8a0e443a07fd10f0d1644b2070c0e100d63dbc47691db1d6503860358f6f11da43ec02380151d6623e40cf817f0306107445b903c800b14cc29785351ee633ec7058f6b1cee3d2404b844f218607e4030887f11061fa440a881101fe03f400280e10396072415a82b7059945e63f4887e9edf45e475990fb008e3dbc8edcad71c5e474e2998eb09edf01ac7b7517980d6125a7b7c4971ede3dcc2568f6aa0f341e475951078dba44b27bccf770f6e3de287dc06b1d6a067c04650c38a0e441283cc49720d93dbe25384a11edd41b675b84a71d61419632d903c9eb31f9404a4f438c7e075a721c5330a62390a487c63d0d0924164828f59047e3d32482c24704b23d0a47fc2c711fb1bd411848f99ee212847b648ef903a003a24dc6fb093523b6376849a91bb107c87d47a980ca1ea246ac2012185234e22b91d29193010404548c780d2022a234c07708d116760d3859c918b115c8bc48c388a2441a0e7c1b9039d078e0dd81e283d306ec0f4420d8c8a41e20fbc1f7041907460dc81d083a706e40e941cd83720732231c44f08c51196227846488d7113c23548c1870641b20f5c1bb03d5079e0dd81e683cb06ec0f2422783f2089a247c451091d21f6210906490cb21f4432483d90fa20f2418c87d1061209643e882490d72354435489f91aa234a438c8d5113d1fd643887f4901321c440447f391921fca409c8c910252276476889c912b23b444a485b91f2216a434c90510d11fc648287f0813f241404f4899920a2262436c90f10d9217e487885e915723bc455480f91fe203a181c8fd06051fa647e87e88d272374349460d918e183245fc8c30c1921b645f860c90d723143064869918218321e4c86d0791215643583c88fe321a41e4430390aa0c0a007c7f1001d1fa63f4800e8fe71fcc00747f58fea003a8ecc6e700ce14cc896519f837e467a8ebc6f3092946a603191a88b8b069c2e2516f8bbe45ba8b8c1a922e10d1e22c8346a2b307fc8ac51278402449a083c45d020d44be033912ea203070488050e988b643a287bc65521ed1fbe22b87eea1c7115c87150df80e6437a417c1bf105d04260e1810884db080c1364231840208c2117c201045d13e622d84f883ab06fc0ea41d7837e075a0eec1bf03b908760ff821c843707fc10d421783fe085a10cc1ff043108b6100822c88fb115c23e448388ae120a24dc45909350c4610283108ae711742b9421583fe08520f7c1c103dd07d60e081f483db07040f6504387ea410a23fc45708fd11ee22b847aa17b01dc85e51bb8dee46ea405c077101523c603988f0a1fb107c87e50a380f6428a868c45721a1475603180671c79474e28f847ea3a30edc1fb83b8854f057c01542a185420f3c15351cf897e43228e6c06f214d0b3630683c9059a23128e5c6f3219142c6264806f216141562ed912c916f196c2fd42d388364152166c8d510d908ce0368201224e1bd416682d3046511a60818468910301b48c6484590e22112246c6110ba511a61b98182846708cc1afc35f07bd119e01e84511082211447f88711102224c2338469091e12342bd85770ca213bc30688b70b75472604591c7802603c285ec20106e642f28e2c20106d21be411751c3840208cc118835f0581411e3229046a31b08048c651698dee45a2456c9051159455e8348428a14b01ec85245a18b42455a8e0c44f08d108d603b820106e608d28dfc6cb10b942561009094a37b183445bc8b711f2230a84ac3672129469603a90a6a31b1be48c645cf834646922e6c5cf0b9916362c68622a377116403c85d1093546e632085a8a36f1bb424cc45900de126239cc7070e71237e47f88dea36b077c0bf481591fa2052474c8ef11d146ce13c86bb0a160d92197c1a1065d460e3639182a3631f848d7c6590d09460e2cd918290cf243c43383c8a35b10648a151ab83f20d241b083a9044e0aa417a51a98dc614ec89651a7834a4696021808c8b5f116437684cb093116ae2d586110b5d120622b8480a34744b48d0c0e51032223a8cfc64303ad467630e86190ba5466e358826b0e7e0b728ccc7e30129465e377919189ae464240fc8fd103d0cbe2e5836b03010c96197832507bd0d96383871e86c30d841b28292a32b1db43ab80d691e30b1487045218d461a9401545198a42146431145cd8b9a188a46dc65d0fb90dc60cc83b686db0db41b883de912323fc46d86928f531b9422891070b6a22443d488c911e1464e1008232897b1bb425e91918d8e1c128c7c42307bd46361b48232a317)) (q (ReplayFast.packedGroup 6 0x1e343df5299915e160a8a6c22922994a5e3f98692a52b1ca439186b0a5272434916529185e64a3e20c8440a51b1b34240486b90d6242a945c7a7118122c683387ca8fff1ffc458528985f24a1e3c99264a43718c43df921b0f954a162159283a09e1f32286c4ef0a194a060d38682a4ff0be49324357843e0d5a932c3ef24c949f64318836a4f7179c34352798da211fa93bc6f5045d49d632c9220a4e71d1421182d924e301cc16e526f8ada0422936c831116149ae43d88faa4d340e43e541eb8caa037c0f552678d9e086a932c31f10b6241c3e552638fc649861fc82f3088d497e1fa86390e2a1f3292ec12d0681496e1fc82ed244949662b485d4a4af1e141a0525584420d5a929c6570bce1a0a928c4ef0a85493e09a8340a49b01cc015523187f248c2925c3f905e646b2924c90b248f227c33252458c62420a921c3370f3943168628542a483196c46c523f8dee125291ec113039d48ee8c481cea47340e484152378c0e15fa91ac34507b20a7a919c0af03a548c620c87e5088d48be318878d0f9548b63c69042a45704ec219522988321112913c8af0afd489620a84468b17162c3115223890e16fa18ac63f21f50a0e18a8282a43f195c90f52218c761a0a90fc5df0d054876377822ea4371fe448352198dee126290bc6d3042d485648387f90f85484e27c8622a4231c7487a80b912122274288503188260ea4818520f809e0852906c6c9042d482e31f908aa413085c10a8695002208c2903c63f03b5481603c8496a407104c1d68444a403293c52180df147d47fe36491fd808a086281fc071207d47ee32c87daa3f301d48e551c18afa47022cbc0730b2d47de0258218887310e41ef51e78daa479a8a5c04f229547d636a805311f147ce11882d32325167e03b859ea3e3013c369833b043547be45a85b6a3db013423e51eb8daa014c24151e9814a43a2387c2850e1e09b28f3c053090147962cd87ee91a71b1c26788d2a357014c47e48d3809a234a8d0c04b11f9452e36491378666086a869c07b21a5441603c90caa13b1b0488744c38dda130a0e5c6c103953dfe27987129ef30c141bc4f758d8e134c38244c389860d1a7b9c6ed098e1c127b8c6ef0e093db67b591c30d2a086c10c8323050a0b041ef836304593dae146832d04293d2637d82309e8f1b8c02e802d0a62222c8964eb180ae3ac275dc49f0e093ac68d4888b9116021214bc32d052d3abe03680909cf7203405e4e798b0622bc45f4e758da6086a732c60f0bad38be34a90c89c271a5410c4e1187fa41d2707c1610211382e022806d11f938263648218852f0a5c10a4e078a9a293a47ec6ef0d9223e68c9823104360b4c10c48b78daa086a440c2e51481210e1ea82a2902b011c268808e8feb1b5410c473b808a085236fc06f0b5d176e02384d7011d171609683ff0c8a10ca296c86106b1149e29386130a59165e16a88fc8b1b165c2c64003800638ba2cec413088512fe01c850701fd0dee3348869119903fe2aa88a9114e425c88680fe869f018c8d482b32341039e182833c81c30c3489b400584d61ac2001c00301c23acc002834f01ce14cc031849f11023afc372912d111a425c0368eb71d6a13540d48eaf218623246f8434f800a018c7598533000603840738ead00da127c75b86dd0f7644b475f8ec1111e1be43e888e91d761cec1548230852b176c8d441858e1e028e051826c81f3105c22340039d52038400180e789be3ad2001c00304863ada001c0031d55038e45b90c280c31aec04b803904f202f484e910e800738bc001876d1d81000e001800500c23aa475a8eb701c2127c75991d9111a425c0318893108a135475790c30dce11441238ead01c6010c04585c519a237c475e87b71d7e3b0421f8e7481c73acc84b837b1cca00f488284fb0a0a061206dc505220901867548eb503523adc1238eac800b038475a84c91d61000e070849f1d6601ac73d88c9000a14cc031806100063d3447c8e068007038422f80631d6614cc228806b1192127c0fc86e723b222344478893212e20644228e0f01b6205407180e700060ae48828e130a0a38443a68e1680c301847a584d51e8d0186031853308a201ac464849f03f21b9c8ec888d111e224c40c88451c1e018426a8e0901b60a52030c7f5069d00160028f4909923d2a002c4bf089e117c73d806b03f201847b584c91ee6382c36f80970072205473c884301f2091c00281831ebe010c1b5859d1ef13dae03081f91ef638347b88f7f102912fe25f84c91ed512fe7b884bf1ed939ee0cf819d069d0a5604b80e2830b3ae414a81849ceb0ee48d583ba9bdf107c1ef40dba12e01840fc81df02fe06048a580f90692089c06d87ed1cea382401e8dee9ceb430c01a8e749cf3113c03081f91ee91fd6035819d1192383404b80e303be05fc8a580f90fea39e2707c06b1192383c04b80e303be05fc8a580f91cf61fd601a87f4908701840fc81df01be05fc0c080f906921fcc4218226a3c720a48154f7f8a6e429c3798f7ea3c3220c4558554902b113c04b90c30072205443f51b58de6429a40ac8150fd2038c07c91b4a3bf18ec2d34f6b89aa3daa8eec42523b7198481e4f75812e00e47ba51d382520422861c0392185470635e91c081c303840495179808e1b1c23f46df8dbe1b9c7b951198dd61c1287dc3fb0865) (ReplayFast.packedGroup 6 0x336c30a8621008e14ac13c8d0297bb337c2518ce68983314402380450086320c638824f19021ba42608c7f09be45d2260cc6b18e231e41e8861507b6187c64383450b5a2f7225ccc6f136e03b41e883dd05462fbc68c84b90982096c8428c9c8983096c2608d4300a634761268d008983129403044b98972096c6a644b98c42185437990c9093e12e4260852b1a3a421413c8d03192d34760308d409a332fbc68c850904b6354a5f7c24d17dd346613c83d107ba0a8c31086150a522a3a5f7cd19136e359413c80ed07a20f7415186210386185430f81c521ae013c364852b04ae3aec98685ad0482343c6558d1d0a1615f45f74ebb8482343268cc2571a3135963a98d089a3326dc374827901da005c00c83d107ba0a8c1eb8597046235943648d190d4e466a030c50b00c135963aa83d107ba0a8c31086150a523acc2848a8e9a33165c37480190386071486b86c92252346464a8d330a163aec0304d1987b6187c8c68d189a93238c443910e9a334c343c140ef81de0b725eec57d06362f72681c50b151d26de1ee83d7136e33ae84282dc91d70d9c47549d5838607040c48191031633dc65e836702f926de4db89d519a132a63279006993f014465449df98ae316412d82310dde34024eac9d5136e3164126824f04621bbc63149d598de185431080ed008e14ac1e883dd054626dc6758c83008e277c67c850b17aa0ac44ea8cf293bf011c1278237151e142c6a190e11a1d276e07b8ca0936f185431081c50386435c29580ed008a0f441ee82a3136e31441208c7304621bbc12d8c80936f07140e08279136e142c5ea89d501ee34b24eac61b07ae430411849b798ba090468782310dde096c6a140ed87a20f7415189e113be0f441ee82a303860f5c0e289db1a3203b416c82010056320c49440ed990607140e089d5136e359415980ed193d26de4ea81c5038203dc0e181c51a5a08040158457136d320e6819311190534664ed89df07a20f74151862103860f5c30a81c50a56115c015820105b2316c69689d51a0634646414d0384ea09e46814d2d9a5a0acc1578d1a9a5b188430d86150c3e32441588ca098b707140e080f693b7277c1e883dd054618840e183d70c2a07140e08d2d18ea34bc67a89db04f614ac22b802b04020b6468589d5057203dc64949df87a20f741518621038618540e289df1a5a31d46a48cf513b614a4295845700560804685823d0eaa34aa4edccf504f6070c0e289db0a12142c6938d2308ae00ac100869d1a1611fc268823b18b5352663a8d2d0c42070c30a81c503fe435c015852b1a46142c4a84d1998e631a463882af04ee27524f0c1c3038a27824efcd1907a20f741518d49038607144ef827704f231c40ff931900554c3e299930ea63309e40e281c304ee31c486b86150c4214ac63983dd07ae421416b8c69055e1c744f649e1843207fc34d802a93bf0f441ee82a31a92346498c86150c4214ac84289de93bb102c21649db838607144ed89dd0055277e1ee81c307ae07140e082d713aa26dc01589df136a4c6c4ed49b7838227844ee89b72637037c64b850b18d14c661e883dd0546070c0e28457124a00aa98ad31309ae316698a8237049a316298accf30482315a989d313049e090c67953139a0208dc68b4d19838607146418d19005607fc681827507a20f7415189249a330f441ee82a31a92346498982371a054c4e34d82189a93070c0e2820100561a6c6a48c8326260864681531384ea24a26a4c6150c42115c295931304ee27746a49315262f093c64053158c2a188422b852b04ee27746a48c790a0a1d5463e4d4988ae142c2848d3f08ae1d646a453138d364c4c13c8928a627086463849d5838607144ea89d300554c4613b8c70a61f421463441e5829e07928fac6fb00f647d2986c335042d4c2e05c81d0a6131c8439386b0a60f117422c85d4a60b18ac83587cca607218c43b53018c8602a431152ff8c5a48f297ec17102ee00aa97dc5690bc2169a97cc45708b6148a94ec62925394bde20e865f02f207c297ac4eb09c61bb485352f38a7e4bc63fd88b8a5db197c0b381f0a2e7187430c85d6a00f07a47fac8330cd13e0e2f192e29bb73fd46ed84a5200d1c2e38584f89e9f45cc19e4d9d87ca0b9497644fd9b3a3e0c1248f4e85bf182c27e858085b70b7c1ea82daa5df04bc8cf52c187fe4b0287ac629249243d2976c26105014bae2b1886ca5d31f8496fc74525bd4b9e3f0868286f31ecc1bc52e58f421f6a971c12f0b4d4b860b581b2a5bf108c3ee52dda07248b296dc63f20951a0632b85e70d014b667da92171ea94b5e20c87e525954b5642f8856a5a7213415d52d18df208ba967c0af03a94b363159082821315c408452818c7e0fec21984190fca19649408444a5970fdc1d78444a59302e41405299a532241a1bcc16d06f14b1e32c8682a58b17b434352c390b60c72190c3eb040e0e7419052c1825a075295fc6cf0431495e0859256a57b1dfc2b952bb87ee111295cc8f720854ade31f83fb21da46b43ae91b0a35f1f948d752b5a55e0afa959c6cf042d4ac63f8886106a94abe41d885083a74a8483f81d2a55b156c31e91b0a5571f9c90fc63b243d4aa61e3831ca54f0fec22252a58c4e1992951c41505e2111a950c71d0c6a1f3a94fc63521e909c61e3827106394a762778510a537))) (q (q (ReplayFast.packedGroup 6 0x57407681b7017e0724283930f18f5072669e85310e96351205fc17f006206dc66a89b718a205640ae80ed0c42070c30d86150c3e071486b874b017e14c41268d048063070c0e2803121ae315a0dbc17f02b206dc63d84a919aa26dc0768c5102ba07243719310839301748968241049a095c4498c7318e231dc404914b10160214635818b18d906de0bf809919aa31444db815902ba03b428381b71a7a12a43a58241049a095c6878cf91a66452c405848e836f05fc66a89b718a205640ae80ed07ba070c1e881c521ae0a740e281c321ae188430d86150c3e02fc3af81c50386435c25481b704ea34220dbc1c50386435c5f584d3049a33fa004c4a10072155425f88a90012203c05e4099813205fe66a815918a226dc633815c81ff33540768c51136e05643a5815c813333540ac86210386186c30a861f038a026425484af1a7a435c05fc24d0a5d026666a89b701da31440ac815d0386071404c8c7b00ba093463890d718ae31e43a580ff0a62321204cccd5049a07240168cd5136e31440ac815d0c420f740e183d10c36185430f81c501320a74297805d04ae316462982eb0402202c8c68893197a177468388090b6a02144f28bf113aa00ac64f91088133072466a89b718a205640ae80bf038a070c86b8d3d005a06dc12082571a2234d437782312326202c8a582a90692331c04c8cb2817f18844db8615038a070c86b8525039200b466a8c5102b2057402e817f111a223c4499097101e22ac40484b9017e021412082570312131c298830308ca15d408a8d0305990c0e6a28303192d0b361668cab0b2e3222263c1c5038607fc0e085530c5a2fb45e28a1f0c9e00ac334820f200e233460f83bd105248f20bfc9b703923354628815902ba03b412b817e8607165c687417f80ba07140e190d7005a0c0c0bf84c70af644bc8968f6f1a1d15ee29885330e9618841ee861b07ae185430f81c503820b644ed44c7a29601740e281c321ae00b40db86ef0462464c40582a906921d2c24784bf0a620b3404c8ccc891f35146588cc503163d1a0bfd14b00ba07140e190d711122024042824102fe202c8c684c7198a230c6a3417f8312070c0e08cab031632fc68a832f02fe347c2d886e5091d131e02e88891012021440580ff0a621d2c86082cc860701740e281c321ae00b469982411a1a0c0c40288a9010a131c4418811097232542cb8d3b0aef14c42aa44c7831207140e190d71a66070488784650d1615d42478d030b6232bc0bf818b19850c0e84b880f221e12e43458c95225a165c2988d3a839300b466a89b701da31440ac815d0d8609bc13a81c9100a200c4039097221a22ac18182eb0e9607140e190d713c2013c26385550a6234d469e8cb3261a47046a844c79a8a0b3469d91c1261a359a175c6210c36185430f852f19ee0174175880b231a32f44618d068607095c66a42eb99e6476463241c999aa26dc628815902ba072402e805b00b23444663880b04ae34d20e4ccd504ea00b44db8c5102b20574042824104ae07246888cfd1a6a202c8a58cc7031632ca0e4ccd505d20b8c12b8275136e31440ac815d01da070c0e2845105d61554453910d225a1b8c0e490d70e963412175c45119aa0ba41718257048209d40e181c50a6214cc0e490d719e634144ef82d5191d072666a827518a226dc0ac815d01da188430a85250e9635140e482cd9a0a34ec8a58cb8839309bc01683dd07a206fc1eb818b0392138c1668b6516e21d7c3a5844305b2202c66642cd8312070c0e080b1022a0434232887f0fd228842f0874b02fe33320e4c10b037e2de408a872e82bb18840e181bf0c2a07140e08c8118c6354c6a6802d0952114402e815d039209d468081ff21ae14942728d4316f2284c50a80b10056013c65b8111100a021412082570312062c68b88eb1a71044684b87ed022211920e4cc8118c6354c6a6815d00ba12a40168621038606fc30a81c5049a34040ff90d70a4a13946a18b7917d22854015804f041e32dc60c811302360214891846482bb070c0e285071a86435c68e415998a2131c673409980b203ec0c58085100a200c4039097101e207c429910f08ca02f405f815d02b20bac346868f0af615dc08d809b01320724329840b06060b32263c0ed2196131c3af8d5ca63304f42d34c6781da1d7c63353118e9632128cdc74b01d943060c58ccc9d77344c6878cf30a0e09d45f449b798a226dc6734d6584ae34e2475c8eb1995317637587de98b70b6462d4c57805a00cc63c4c53849a095c67b4031806200b46384c5198a2070c0e28c5318ae435c62e84b1096634fa62ecc5f095a317262bccd504b6315a629ccd504b6314c0764d1981722a12628ccd504b63142632d085191d31460768c5118a71d946334c519a3231946b28c5d18a2317c8618507110622ac2aa8537210a314a1a7c0970a760d3a68ccd1901d9359666a81c3038a435c62bc24f18ad34663a68c66891f01742474d03838606fc0278140990f08f467a488b9186062c4454c8380ba016c02c8d251a1642546604c7f84ba0954690913719e9311e36684cd0a3a11fa5f7c61b07ae1d7c3a587dc8a43070c0e285208e5f1b0c30a861f188e16b48ba869f0e5d26de3b080ed81da3352260c507151d03b60768ce88973025c05e40ed87a20f7415180ed136e12e462a84c1008e) (ReplayFast.packedGroup 6 0x3fe367829b0431026616b87630392334c036809919aa00c407f815c8393026466b823f0472072216bc09919ae339c1298259039333440718cd4813302640d48ce481330f741eb86150c3e026418181c900d201b4037806b05ae32fc6608c8b198e090c11b82af199632f43a591ff2296112466682eb194a333c2d6853b198a15f460440ff853603fa181c0e30132070c0e08cbb00d605f41b3830281c7011442940998132010407140998132072646480e281db070c0e280ec813301b40e4809906071d8c6688cd3047a339a0e4c0991116052c1e883d707b60c0c045806900da01bc0e486c3098e14bc26f911906fe1d7c22383b88a5f052c30d861f0baa345411b8002898f06fc0e2855322721cac06743038132222c2978091098e0804181452f8d9a052c1ee861b07ae187c034806d00de0b5c18181c90e9644642ee8003115208dc6968d131922344468f852f114d22a630d814b0c3e17741eb83dd05ae349c6498d251a1634bc698852f0572229e2da8c0a83934c4c0e4430389ae4c540e4cd2b190e342a04cc88b0d9e086c4298219053600c4036809903920bae26b872b22f1026614d803100d201bc1eb83dd00da0b5c1998449037e185430f85ad0aa60bac3a58d2d14b62a945218aa306060262175c2eb0061154e31086150a4a00c4034806f1a4e324c63a8d231a4a14cc2a9488b8126022c26d84dd00da345444588531ab6090c694488b99fe08f46ad485385224afa40fca8701722ac2401c3dd07a206fc0e280d101aa012c14f472f894a44b2372c041011d1a360e181c5040201ec015468b8d923dca2a9c50715bd05fe2f885e70929038e26080e302fe154a2bdc63907ea1f322bbd0f70aab40dc216455387ba0f5c018807305b2070407940ef9a5612ac69240e381c603ba181c3030a5f14dc2998d4e8a4301ec7a444cb8c721f32077c0ef098305fc3b3848f87ae186c3ee43038c42186c30a861f193632842988c9881df05fc30d83dd07ae0b7407791c50fbd03be1ee817f07ae0b741818c5501de324c6938d2f1a1614dc15c8aa281df09046968c911a3603bc68943038062186c0bf83d705d61d7c3ee42eb80da072666a8ce70486334a0dbc1b71a16096c68b41b784820924695417f8e9a33c20acc50b17a903de477811c81df14dc55140ed8d361a74015403181da00c4071c76519e102fe5ee8cda813315d408a8d03196900c601880e3013203b2018c03101ee080426380ef02fe02fc25384ad1a7902fe0bf80ef01ee038c37a8231055231bc39880310402131c10f80bf1a7a0c0c36e8063012e14cc8d140bf838a070c07b820102b200ac63786210c2a00c42638525017d05660bf8cd501de03b407b80310402131c071874b0b2e31bc02281590a0e430c44188ab0aaa093c647853319f905fe66a80ef01ee00c410081c3038a11640158045049e33420acc04502b103be07680f70c4218540188201098e1494071874b0b2e335463783dd03860f440e28d430a0e03bc22c802b008a0a746808275151d03be64e8d4d0a662b7a071cce1006203dc1ee83d7038a070407180450a4203bc11840e399aa00c407b817f01c6188430a8201098e14941ee83d1053a072426081599a86093c67c40e384de03fc07181b681ff01144f040e38402131c0ac80e3095a320413a8d0081c7080430d861f01c603fc37d81c904ea340412c8cf7212a463485390c90992175a071c4c702b2038c0e4d31718e1038e13a85071a0234140718576836f31f413a8eb282b3056463c417f87ba0f5c07b86ef02fd0026298850700110576668824b19ad03de0db80f681ff188430d86150c3e31ec13a852e81ef03dc66a80ed02ba33540e483d707ba0b5c07f83d101ee0a7401881bf05d61a944e9898f04ea02e467e89eb239e4422175cce119aa07241eb83dd05ae03fc1e880f7053a00c4263848f093e0bac542827519f212b468042eb8c42186c30a861f21960baa263c1c3038a115c023802a891f33540e483dd01fe0f4407b829d0062188430d86150c3e1494989848f09960bae1758d10891f4c4c310861b0c2a187c8658ebb05d708dc29741c981ee3354639823718e103fe6708cd507ba0f5c0db82d701fe31cc6348533055e2a8a07fc3d707ba06dc16b862101fe0f4407b829d19c200c466a80ed0c2a0724247852505d6131c13a84c0898f33cc8ea8c8f0dce14cc04b82af2345123e0e181c5008e00ac4a98533191907260e181c509420bac023802b03921d2c69689d313de09d472142eb99f2325c68782750a660abc5eb41b781ee33540db919b26250b3656a8a6301722a320e4c3d107b6127c253928d1a02356c2cc859b04ea358465b83450636275a0dbc3dd07ae316a07fd08501fd056613a8cf881ff0f7407b80ed0c42185422b852519c233541eb82d701fe05640aecd2d0e964c4a0acc9ed13e2141c2998c9681ff31cc6348533055e27c207bcce1038a070c86b86210c2a14940188c6f038a070c0ff80450056435c66d80bf8a0e254204cc74d1ab100c666a83dd07ae07140e089b702b202646a580ff1aaa00c416c8d1301ee0ac464d853b154500c64db809918be05646a5803119aa314405f815c82ff33ac11840bf80ba070c0e2824d04ae3acc69b90d72296202c8c68d3f196a33246ab84a5111502660bf80310132335462889b702b2)) (q (ReplayFast.packedGroup 6 0x3aec12382451b153aee765825d1af9390e03491c89c631ff42a94d9d80d6060a6b3c0150305359603691929ac7006c06847438e521d0a6b0c0c7053932f621087450e9232f26afc14d06b135760a581f098ef190c63b4d598c6a14243e64d57880e0e342164d5587723bda660d0512086042c6604d5385760f1c1aa48d58cc2109446a4d5187d21f2a6a7c7b30fbd35361ef86611a05352e3908f7e8e93108c3a482d91a8f1be463c4d4587aa0a926a1c73d18fd34fe39887a118f134f602685a69a7710943308d1a834306840f84d398c2218742954d37826a0c1c6954d3585de098c211874509ae32f437c90809a671d1406b4d318f9a41fc2a94d2f84ce0f7a153c163054d32ce1f48cb3085d34b6034808e998f03346634cf38ca633ca695c15f24dd34a681b81e69a2f217c42682210716345a693c5e30ad245aa692c1c3060e414a68fc63907ea347c0e74c3781d630da691c78d24353486054852886af0b6442f83569a3f41fc8214d1d81b207ba68dcd132581345e92a83c705753456107913a9a2740f40508c909a230a943b3829c9a1f0ff439482110549343603b82309a17198446c4d078812405c13092d310e5341643d90169a0740f40538c909a031e641a04cff824a04dc0154cfd8caa43e267cd069085d33de20583a50aaa1cba679ccf3085d33d6236852699e740dc0f44ba78812102c5d34ceb89ea324246ac8d500e6476a59fc3d9079e0f740024b0d967e055c5864cd787b20f3c19f4c3781d200aa5ddc1f120c6060a596cb2d186e053c5dd4ccf8a5613342944ccd87fa414c83b83090d61315e320846d18ae1692665d0f708224ad2664d03503d1331e32281dc998b02a40508524998702bc0ee4cc18f0a0d1263ac7b118e932fe092802a997b0b6465682dc997713cc27a826c995710cc65581da800b41dc00283de9973102c2038bba996f012c7044cb580964552659c875196340e42cf4caf80e64632656c073232532ae02480d2994b076c2198049228932861108e3083930724358802701e1327e21190aa993b0c241ef4c9b82ae078a238c47119331e5c36b4c978d321a543da4c9587be41dc13386b09927155487c4c9183e240f403880f0991f008c0c14c8b80d207ba644c7991e7d321e27591cd09c13216036822c99070f1c15e4c8188da148a63fc0a704d931f623685ef0b5531ee19183de98f3198421287de98ef04ec0ee4c758f5a1ac2477c64311dd31c61338f7e98df101c8354c6d90f610b2635d04302161e142d54c698bde4b8a633c40b03d1319620080cd05451d1e3a38f7e98c710741ef4c5f909236724f8c3ff13e1316e0ab8c598ca6079a62bc61d0a45314e09a85aa98a31cc415e489187b20a92438c32905491e263c4889085030a04288884b90e2212a60fc12d07fe077260cc3ff08651d0e1fe82ef0422098c14f473f8e7e1d0c35844bf894212fa4f0c9df13c1302e0df930085bf180c16f4bf187d24c12138c3eb04e12fbe009904697d7192c82d4379883e0de25f4c5691f052f762a6929c83cb194c0f241cb87fe49720dec3ed247900de01b81ca813f06f404f49db87e2276a2a9c3f50aa52de601f909c94431b4c9864a15807a4702509c3f3254127c6321922a852f012c14b49ef88b245a24f6c41720c91f261f487c88e7314ec37182b30e7108360df820c90fb070443e49eb87f60762346c4590d191fd602987f4893701ec24d49e580a645624f0c66101ae461446c86f10f69277e20b92ec84fb4aa413e49db8c6e4c2a4eac63722ae4c2a4e9c65b0bda1a0a4dbc62d131f0fb433488a525fd23be21981db014242ba475c13903b9230e1fa8639105240e40e79257208522ae318811507ea073a0e6c5230a4e187405785ad02160732454c65922cd229e31e855b0cfd222e3f190ea9033192c40bc62d0cd1201e1d284308897112c0f3473787fe076207bc097006a03da397c653029e079a384c65b0d871f9c342469182ca10741ba461f85b20b74050924c8b3f0fa491745538c720742297c0510b424a3226bc4230e8a1f621aec6550fb61f5c2028731218a07a21a5c3c7080e10a41a582ba86b70d741e1835a898f1c1c39b44c18ca2158c97985b885331b3c14c82188607135c8db40ef8386071407742eb8022432216bc14d19750a6e8248a9e8393008489841b7836e291408a8a5c836f046c08b8a3c81df07fc025802a81cb1adc88740998f66177202ec51d21a100b667481c917de01740db809901fe00c403d8bef00ba026407f803105ae06dc039807707ba186c1eb861f01ca096c6a68ccb193a03bc016829b05ba357c2ee8d630566229a077cd4d0a7614cc6af874f1aa503965f7805d036e026407f803100e601dc6928c9301de14ec2998d2f0e9e349a04cc0991a56095467a409984b6347202ec09918a900b63848bef07b6187c0db86f505ae167c077825b049a353464e8ccb1a02114402e86cf01fe00c46408021002200b404b912904360864199833504de32dc3c1818b01f6471415480e5102e206440787ed111e201c25c86910e5e021427d8d43093e4342077cbef05ae03bc6608d251a56320c12a86dd19ea44b436780ff112600c463a8809002200b40428c7f031632b216bc2d704ba096c69042d79aca34aa07fc04b01fd0a6e1ee83d7238a49c48c641c9898233a20aec1970115) (ReplayFast.packedGroup 6 0x79a7a5c64f1fea079a7a2cc750fbd37be53d80b914ad36d60228d2c98f70cb463d4d9b860a37ba6cbcc9710b936566cd8db51b2e08f412a8d949b6b366c12e82471b29365e6cb82491e89366e6cd8db5047209446ca4db59f2e08ec6e04d9b9ec63d341228d9a9b3336d46cc823d04aa369a6cccd9904923d2a6dacf7b1bc208ec7d04db187b20f3c1a24da39b623e247c6825d1b4536c69be8db5048e36c29bec249048a3eca9bdc6a10ae54de60b385e90ba94dde3649118a6eb08e4755536195420b94547532ba6c24caa9b9d0d1066a16aa995d32b15393e9615982af1f493f0615c8fc0a6e31a8434a87989f0707fc1028f82a6df08847c951a387d2468c6a847c38dfe1f0a9b6ca7105ce29da7c1c6ad0d3a3e0a9b5c59f07d241aa9b4c38d17e14d9e81c929e9fbf29bc1728a709eaf386c13d8f569f2b193c2058f618cd620cc0f44dbf9f2a3f7c11e82491ec201146df5255881a4952803c64f0816401a9b2c3410efa34063698d00a6c7227c336536185ce0ba4542535f871e291a9aec64b0b6d4d0e1ca8aba991f006c647532b85c62a2a98ad08f17d5051e00e8011028d0ad620881bb05694b564ed906918a14ad696a831e9fd3104439744cba56a420a1aad2171fd10a4e1fa88292072154c26580af268503e614980f8856b40d442f886703c60ad41aa511f8f421cc43eb4b2da23e4d6a460c8c1165930a63c78c2897d3190c5f450dfa1be0db25e7c64303b52c361fd922891832f3c586436f818e04ac0ea410586de04121b8c40711810a4e8c283fb2182109433081f106d6477406b81bf020a0f7c167829306e207528fbc01323ed445e0ce81f09b3b4c546ce4e51a0c2445a6b8cd7104ba4caa71fce3f1ca209546b84105820a4d6e3c08310a4fb103c93e4c8384420e4c6419254a69f1914095934ea6b30fa41c19245209e240a663c401198d4d5e1248f9091d7190c20080c711d54d5632f917a98531e3461453539bee458c756505185f241429a8c2b91f214d3e06481d6a69b0fa43e642ab85560d52675c61919d54d2e08b905ca69309841f587f081f30fec07c4c658e5631926afc2f9070e357a999c3ed26654d1e83d8875073210c2460c383118141461f69051264d4d16011801d01e14d0e38a82a0982f1ecc8be4c0fa686303c60b534387320e246175341861a0dda99fc2f906394cf63c98631022e499299dd32720fe491298dc397224606f2828c11b26350c5e480882707da414418b9042a62f18e498b5339829e064a99bc74505b14b0e139886690ab4b0c42a4d4f883e353a99ac11b0f220c7a607c38f181d45a620e9168a3b347644155333a0f621d4998c39908590c661fa83189a8715b42b58310859f0b3c6a1532f8fc634ca996c6c9043533d62ac8cf4a65709447205329906224348375317a62e41ba18cc8292072414418c9042a60711d436b48c191824c0c214532787da18cc08d81cea50f18e408d9286a64b101c216507d87ea18e4414903920f9316e2078c5aa6471a543cd507d8aa641f43e65321a5a249dc3ef531f9052073a45bc053116d49f60ab865306b249f40f3531d85e21054221531ba10e0c7a98bc90b0ffa06f298ac015003a022a3e7c63907ea1f3c2a95313809639d2988c04b00920cf2987c0d51c09359e9858d6701a54c36881924c867f0d04027833ea26b0b7416c807322694c2e00d801101a50b268ee84210592111a854c477027a42a2982c3f7257d07b621081eca6031904295861d0b594bce2438f0a85930b2406b51d587fe47520f6d04701d601ac0f652e3a49a011419e52d3893e2de28eac12d23aa4b0295fc2f123594aee1788440a56b18042dd4bcf82a605345e752a98d4e1a7c3da52a18bc215a494ec46d21514a5e43288faa527084c1a1528d8df21ed2938c20304020b628a6c229229a01c416d525d8cba1f7a92bc3ff18ee04ec8ea524d867a1b4c10c523d8ad21784320846d0b4905d60ba816f005548ae024804b0685486e32090d4a3ff362c6be823d1af547de00880f098a30f94217421f843e31428edc83723b3208c0c94cbf93e20ffc0df86450b8a08345f78cbf1831475636991f70679318e480922e8da70cf4369834090770c1463143c990760f228e6c3f3245d08961128223252d47260948340a2d71f8c8b5460b8ca2426c45985430c1616ea8e0c419236f1f8c96551a3a09e10ba8cdd04f2085464e2828b78a31b1ed463c5179882e40f2291c6410a453dbe08a8f6ea2d7105c95d51698cbe05e40fa51678f4e158c0ab85baa2b3094c7c647cf90621f3a63fcc7f07bd36566d28d9504a636a26a5c73d1a95455e1fb91398fc61112898c60f0b4d3aee75d8d811d8a092477651298cc2418262ec6e918b9448e834842ca2131e9c86bc5630897194c22550c38c66430a6b1c8c90082358a861c115039d05a60b4914c9b7336e47c8823b1eb942161fe8323210935861fe820f1ac1430620b8444a157095c12d82411f2d42761fa90509ba3128c6e84daf9b5e36e41218de8991701ac6454cc187ea3302698c3f50c7234c2718c0af1c611f3e48687cea10b0a2c1ef506383e201c481e504987fa04dc06381d4a08f022c464804303a93e0e3cc833e9ae335b46b882531ae53dfe37c807304613dbe1fa90511e9320c49494f479e8e09441228ea89e8f35f411c8d7a9d77)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac43f88830bde178447088110f0e25dc514810d0c96287c0a880bd012e026c1b285428393138422b8efb0392138440b86af92ce154c354c829119a19b20e4c4e1102e259c9f28765129218e4057855912a21dc44ab864d0cd6232c4669035039243d449441c9a07218e4841893712ae1abc35486a30d361aac70881c9125e43dc8ee8920904b1e349df4817902e4f9422b86750cf6336c830481788ae3bea270c949102e2094270845711f625ec51d8f0719b626fe33c867320c125ee27088250bd6259a47dc69b0d5615d43cc84570f1a3c0a412c4e10c7220942a693f3119a23ec2f485e114623dbc4bd482589c218e451a88cd104a28b24c3c3f7088d205e4a484e11a6215244c38817137e18e45168a351199054605887190fd21fac0a8848b0f4616fa51ac54908ae20a42a980af207215ec38a852712a128b633488fb0c9a1784518481789c215242f58817144926fe51d8a2d0c824be24c3cd3112924fbc4668825904a138431c8f6f137e17a44c386690c9a25ea4dfc63912ce23ee51a8668904b13842a485f1102e3dbc4bb44e189c2152434387e109c313844b348178c7a4be2271c5091e0113862a4845709c2205c4668829207231ac9f98553208615ec05787150a4e1e3451244e18a92115c22c84e10dfa138c22e86490c9e193451a93070ba6052c3d087b3104a4de40ce9059137d209603f897b074e065441288fb0f8128d6326864b14694fce1fa8829207235642a953f192ae15344a84c6b905240e4635909c9a63141c2828d30a7df20a481c909d0afa410a9e3c45708ba18ec9e385a727db1e140858d1ea78f115c22e93c6a7d7196483053e98cfa33c4338867720c14be622d845725f2149438a93e7815e34c29f2c4571e0d148e30e852286c715f4235435f86c60d7a2e7c06d0b9d44c62b4913124b14f8e1fd88eea7c31b2c8a94e1f8d76387a9efcf211e2e129c7854fb1849e3eec1298fb09f773f6c1258fbaa7bb227c334468d80a61a348fa53db85e640c2835c3f520d615ea048c1a901210576035815c898b13147b153d980c614cc25f53d580c614cc8834e1f8072387a89bc04f226d21164228226a3171adc258918a9c5b1edc79a4e1f8a16443a70cc5c9240935ae2ad87590eaa035471693d50ab603543ac8d6b27b2156c06a8e1f0eb2156c06a82431c314f662ae855b01aa387c3ac8f4d049e385a706c2771c193d360368f4c9c3f1d743ac8e1ea7af1b4481d53d58ab61d643ae875501aa38b412d8df4a25b0fec0ea40018942141435d912d0002443a38fc70704f61c7a67dc64119f616b2754d1ff04aa092475442b588160f8c17c8429056a21ca9e9c11523b2430a7a2c41b1e894f461c79324a79f045484e86bf914a20620fbc65b082e07c201dc03b0d7e07da989c33526254f3614787f4996f0a3c65b4d498a1600e46a491b2a7973ab4762823b1b0100fe01f81f6a79333e481553c78c7616929e2c61d0c2616929e1c6410b4948ee31c83f524754f060a6840f1e9540ee31d85df20754efe31c86652122410a9ded09d2312079a927c3050756493a3e3c8f71aa113fe3c686350ac6192c95288cb119a22b481c857f0f961f1c1e084ff10d94ede210866123ba07c40af8c36a6d310b4877866ca663108c3ec52ff8dda125294cd2f714bd459e1f19330a18b037c86250c18c9619a271fd2450f264a626b8cd711c7d3fb6329916698d3190c6344bef837e2fba64dc40f193534ae1fd90c08e8f048c695426b84d61d1a4e9c63b13a53f061f692fe87bb0f74016871507a20a8a088c44f0221187e938861e84fb0fac13e49d587e227527d2c47323a600aa7c5c3e7276d395e20393689c9b3fb48028dc99b9212b46f04e479f16391c72b82b11c993e2e7d28fc11f154eee1f987caa7730fc40e853b7a2460742707c1211c1d4ed63c689aca0ff41fc94f53b388161cba819c8c30aa60f6481953b18f2a1e0a888c40b22214ebe94f8a8aa7034e045384fd5803600440674833906619aa6dec5a90b4e1e5c026847e9b7736ec2518dbc9fa33f442528fd4a73b3fb46e4939d1bc14e2e9c585aca75b187430985a8a7570fc40e74ed79bea3b742858ed6a75319b48778430a74f142c6fd539f83fe4e7a68ac3fd053e3454151524d802a0c1c094924c98ef0ffc63b51d38ada474a76dcd7f1db6092476153a589623fca41dc1c110754e8e67f84329b4b230c4664da39b4a368a9d0c3e703a13fb67f68ff9094a402a9cfc203053d4e762518dd29fdb12ac2588feca73748ac8a253998e2a00b2707c5711c1d4e5e314862715c14e5694f8a6ea7274d8456553919b5211f2855c6c7090136a61ff8137009a07526d2d0ab1b52090c12c8da49b5342ac6d4823f1b814e3e1f489dca71b052c7a55389a71229ba9c5d0d106854e2652b89db14f54e1e5ca871d17914e16182841f06e9474e18391d2a7071b3c8fe4e0f860e383a9c0ca9b18b62a9a19dd0d106754dce1999372a6ff4c44068459594de0ba453b433b8b4e0cec2d2458b8b2a162a9becac905ce2a7a8ddcc79084a46ec0f851c98f2a472264ac3fd19294d067908ec9048e3baa91ac59f180d341e1728d06a00b401480984ab1bb13fd61fe92348dbb3c8436e8f0a8d9b1b3423d4fa187a60f2c1a24f8d883e1eb49a04f7b8062188a7b1c06f1e9b011404748339066) (ReplayFast.packedGroup 6 0x4f424c6c41d02ca0eac7bc489b915e226a066c62b0199262e8f188cc92ff0f8c1cb842c92ef19643eb496b883e1f724b3c65d24b124de209893692af393c9a88fca928b105c930493da6c6242a49bc3a91ef124163c693ba8137241404d824b049e08dc7cb409b813608e48ac47d988321f62497cf150a623cea20ac415257524a635d8d489243129c2598dc48d130bcc344409b9f1208f47d940198032026c4b342df8ac6045416f886c8b3b0fdc2ce48a19eba3e141218f529127118480146a98d523f02422c5070a0a38023e9cefb274e3c6a22ec845112511661f8827903a103361f490f0804318b401040bfa76640dc4ee40398956371a00cc62b007202fc0df86452252033400c892112520fa41749160817f006401c81bf0c5602fc22c89c52252190c512859f1216227c4a244598032193c22c8643144a1fdc2cf445987d206fc830865d1452430467b88cd12ee40e4825908313ed02fe31580bf12ad0c662118d9e817f00e405f81bf22520c6400c445785d2314218cc64d0a9a19ac466903908ae11741f4859f1aa2420c3c28319139626f409d85ac8633193433588d710f60e8c4ee40bf807202fc32180190c9a153433588d710f6233481c88cb206a06fc1f4859f1aa211649e889cb1342282487b82d3125d02fe01c864309de15343268019037e19ac46688d7207221ec05f83191342354218cc31908b3167c94f89e286330fa42cf93d112fe28241d282d3085a10244f940bfa3ba0364212860f03e2193446c83190e6222842a14099a1de10b201cc039017e006404c89b10d36233446b903910f618ac1f4859f210635449e889ad132a1e144cc8135249e24f41fe87d31349026605f80190132266422b83e90c564f4443a9039126d026632e845908ba026249bc59f210635444d689950f0a178c629469b8c56430230ac54d0cd502660b68098817f00e400c896b07d218ac1d28615017e193433488d710f6277434d81c12251185600c89a90c2a25ac1d2862b07d2193433488cd11ae40e449b887b0b3e4f4421689ad133210243208991134a0b4c2a690f513192516334864d143d24de81c803921062652351cfb11f751a6e01c898a8a5748e44664027879e4a3a00cc52b00322512010c667114a3f0200cc9570c9a1f8c351869b00420064013893705e60bc410c80f1125e08c48ee892101be39547258e450ede08f472e499d9f0e3f3411b8fae926f18ac3f184190cca233481c9083130e24da355d249210514ae29589450fc60c4c34d86ab0f3625d63c78f3e927b115c22e86410b59246e1b580948a5714ac4a2893708321f8c1fb893d122b0ea4222452b807214ac9f8891b0c5606fc322912927822482295d3f10a5625d44fa85c5133914ae3f18915126e0ebc2954e1188320f7a6e8c3fb235937063b3875101ad36ee319879120b93386993926d0b05116e6708fd11b81033622d84570e560332636c3990f1e0fa48419265121a0f0c6364ccb84c2037c6654d9f8e8a0b726c2d04f13b933b608590fa8b3b0ea42ce4a2d87ee28b2672c42525d933866dd84ab09623f3a644c2f907121e9c93e4c6b9eb63d441208d9e9477109464848b187d222c251ac3ef20ce4912518c65f26f126863c689a0945b0c141d4834093ff0fa46ab4375860a0ea42098374937f153487a49a18f1e27fa4bdc75d01ad257e7a393ca8a572c3448d40cd8c8a03342954951919a40e49224949a06e4f42419c0f123b9205e2ae91488fa74a7c4c647998fca4b1a357c6570ba919ee32e85d48cf3196c31f86828ceb09d471346739f6e12947dc461b8cba188a235cefd1e1612946c4437d8c9e103c41943198d461aac0b3918c817f00e44d4409b80721a6c35587e1013618ec31f93b51911026e01c809b27d606fc4d0855d037e186c34d86ab0f3e4ed43cc8cec8137116405f403988b2026c01c80bf817e0c646728cdf0942205a18cc31908b611741be846b0ce619e4311446b88b2257c9ef437d88b6117433a867b0c450c664a488171e5502fe22b8f0719b626fc77e40398136127c22c845712a2257c01c8ef91dfe12ac6c18efd12ce19b44669039208602fc0d487bd1dc902fe0108019011900e64a88039015e1aba01cc09b017e128c4a8895f093e3c6479084a51b161f4c7768f33004200646ff803912f6469c1be808d1cd63a440c480fb06322334336896686334fbc18c909920724fbc82186bd08d525ee28587651e591f4e0108019012102fe04d895f093e116401080191e1a12c46c28f0b017e024477340bf813611644af8f0d1e2a3c2c22b80bf0d36116c355897b0f32162c3dd87d31e2525ee04d845912be3c343de8f1092bf127c351869b0e09254604d849f0d461a6c382845908ae254477c84a71dfd254625084ad1e19252622c84571e0e128478a49118962374247dd07f13b513860fd81fd0fe105461778e108137026c4b384e102a2205e9f48ce1137e3c7a0a8c81702a2257a40bc6ab02a21a6c3cc878d1e4d05464a481510bd64f1a408c42103e111361fb83050752230a0a8c9670137138433681510136252422b88cd105240e42a9857b015e1c540e4c5590a4d05460e48151119a20a481c85530a1615ea0a8c4e10cd9026e270866d122207242708949089a115c46588cd213622cc414903927de42742a990430af6289401e8e1f0d7a)) (q (ReplayFast.packedGroup 6 0x43c20b6c65d02d9305e2068d168063190401849d9881e27624e5c3e31395074e31b81d2933b046c6dd4363807a0d8a35ac6b506c92446256891082db05b460b46eb8c762672102c2050dd50576021815c98e3108c8ed49c58c7627124f9c4df13e51b1625393d4807f1b0401f431b8d8a454a01dc31b00752cfe1ea8b3e8e4b1c94638422583f208925ddd0631775073632081cc99071034641434b877e0d2a088c03d0221359e6478d669a2f0b9c68b4e2387fe388a1b8c3e306e10c2618491c8a0e319848dd4fad93e24e426afc40f1abd3e3e32e90590fb53e0e0978cc69cbf344c9774c6584c6319204cc0990cd138464928e111b6d068e17081a31cbe0abc7d64e1187f20b849cf8715005a080e10182051c2136de6db894105ce24aa7adc1571d2d1d2e100874b1eb63e4411e8fc69eb708dc1278faa9d973b2c0144edda0e23b42767c64d21e536de1708201040636da766c3e727910cde19b83b49d8715cc9094eb9833a06a42eb4cd387ce18dc0e744398402080c1028cd308723b4a755c43f1da536de211933693d30ebc6db48158f0a20523b4c3e713d10a96152876905393a061b58ef69b6f08140ff8db69c971e8470ec7e12309385632c8da09c0319649744df38c621e343e34db7867a04d47c14dad8c5636161f483991b0a420a6d0c7e1114d335631589fb19a342448604c818bca1a1a13bd2391c023b0c6f882771be925fe4bf83c3267931ae17c933c93f718ac6a849e9a33610b24ecc1572211275e6f28ea303163a024dad0392599267632b85df0cfd25be32788a18c5619a240ac10b2075187e31591a289a3172c2fd443da30e31e216bc42d24d61f020d1c73112ae0acc1588e4a811b098488a4029883200a2018c559190100a634e86ad0c3e22848cc802900620fdc1fd843d05ae1e6c00b81ff004a20540d18715002e007c4eb896f0ef2023426884db0b5525be352869d0e0a464426f85aa85af22848cc803107f60fdc0d180290c3e1a7435681a90f3625bc4eb82d70b5525be34e86ad0f36005c0ff8025102b033c4f442d78062466421e88a10c3e007c40a86a523221c543bc40318052187c101820507be07fc668827719a900a68cc8203003e00a41028031075e40c41fb896f13b20f7c0e089b502fa0b5a018d199040608144ce803107bd267634e86ad087a1e6c8f1899c8347005c01481a3027d267610081ff133927a64f4827b04f23d6a4f4ce1504ee3872450c61f0fc6450c1fb89e90d3a080435681ff0f3622824f4c20103fe478c6dc82771b4209047a949d78f1e27ea450cc6b1b5a3e3c11d8db68c3f00b430f90768e9708040ff88a08c3f0fdc100820303fe442c76789d70c3e3ae4755874b05c60b644f4461f93ae07fc100910b002e080c0148edd046e09d41718ecd1be627a43a5861e9dbb07fc100910b1dba1d7c7714ecf8d3a1ab43cd878f040207fc7678edf046e3af2018c017003e00940df80cf00613b2e101820507f24e7c9cc83de9d6f1e3c4994dad849a08dc6d64e63829e398a754cea923fe3b2c11d8eb692ff4914827897e9067007c0128832a493415c21851e38f1e275a756d1e31d5948e67618eb904ea3b72761c27b04f23aaa4fdc78d13f535fe1008ec303fe3aac100910b047635fc8b88ed89d5b08040ff8ead1d8a08dc76a51e3840207fc9ba8ec2a0a30e0c82851db8e8a1f7a8eccc3723b9473e53e854d14f5469e16e9271186d463600d801101a145668ec909ca08b055c1c487a7081e41122aac55503cd452618283ab068144ce3188868a253102417292d4a1df10848324fa59f4a209a86bc14f1e9528ee3308a3aa18b1c7480150afa06e43da856c3a513b942661728902a0ff1b1442e5067864a0eda81fc3fb0c7e481c81f843291df40f483188eea0c3192c73550598f5e1eac3585057a1de19a281fc1f71e8a27b2801c3e9250610ba7f9c6590fca10643ed4fd1a06a19ba7e7c3e30c724c6a7e5c65b20ca00640f84fbba3b6079a7d8c3a507d202fa7d7c8292072427482b87ca9f4b40d487b4f97a18a43da7c4c3e7074a448c8614f878f1e0e643e34f5d8c7e4b1a670c633023633827a8c14f21ad0d9e1b38c848dd71bac3c086b0810f0224043802a9e8f09e405e4f458142012400c4f3b8796076a796c3430fea4c02788c075092d3b6e29389e51d6539ae313866881ef427407b85529cbb0fa4917904f13fd395637a82c706be08ba727cd9b0f69006600c903e9c8b00649f14e3f80323d12713c019276d389600c8fa49c4700649d14c958032325267fc01919fd05d600c8174854f00641534cbf803232fa61bc019186d333600c8ccc800b00640024b3f80322cfa63ac01918e923be00c88ee8c3f006430f4dc780324a5239fc0190e7d371600c92fc9b3f00648564d7d80324c226a4c019215d314e00c91328d630064358402b803200aa514c4af23252896864869f09f1287e03791ce941318c471f49f7808e11f24fac79d22a2169a4f9c06d234d278e021806b032e02324e5c397017d27162b485df0b4926f620c925c83a70fd405c81d293630f641e7833c935b3a1c6c0818b1ccd03be00c80ef006126a64d489ad1c4a141471149ad8a12142c7f949a9a02a389c2838ffa934b3b6c4d28d8b04823b2a4d2c25b048635f24d0c40b1e9526662da8f0a932b1524923499187ce) (ReplayFast.packedGroup 6 0x1b3c1488853042e004c008832d0646470c160869f04da0d7c1164033805e3c1401d8d9100b23cf401e909700663cd470f8e0300123cc412e82551dea4c4c75f403380661d947a0405980660024798803b1b2200bc782803d212e462c2ba87bd142a3ca477a8f411ce219f40d385fc806700ec6c8802f1e0a00247988033007a425c0728f1d0a0e380c06d8f3500123cc412a80ff1d7d00f601d8d9100123cc4677888d007a3b8412e824904aa3bd47688ebf22fe3c4c0318f3900ee016400d801124ee3dac387835e80c733bc8d48e39058a01cc8e38f6c80b3002479882c704923b4201ec03b1b22002411b403b80123cc401e8ebf04a600ea01ec03d1e9a3b4201ec0091e62091c01dcef523023ca2006c2951e71002679480091da2003477a823f09a5003600691711b210036006803b1d7d003679480091da21b247b98f13001a0024768805b005e3c1465b876f1c063c743ab82b31e7100ee004823b1da100361208ee0801300ec3b7800d001236440178f0500c639c401e8ee100b238e402b807f11122024042824d094a3afc789868b1e5101fe770803b067200246c8803b00c639c4377802f1e0a33bc35d8f2909b245d479e8363142a093428584a51d7e380c789804b00f623f202cc03b001236440178f0519de01cc2cb84c31e723c4c25280591e6a09344948ebf2342380a02cc761007700246c88f1d00763bd402c82571dc101660318e71005e3c140048d911e3a12bc01d8ef504a23afc006803d11e232dc71c8e0300ae025c2838085100a425c407910f01761a3c088403b801236444058e9500b200bc78284af001a018c738803d010a201484b8a151e7a00ec70193131d7e28a479a8763051900ee0178f050a0e00dc2328ebf0aea0cd43ce400d801236440318e710322062c77a880b1d2900260178f0500c639c401e86ef19de382c75f80911c06002471c809700763c74283800d1dc223b479c807f017a09ec3c4407f8a0e1b0440988e30e3e1e22006c24b001a3bd201dc4dd0ec23cd413d802f1e0a142c01e84b9102620fc8ba803b1e7900260488e03005e3c146778e0b1d7e1b0403686ef00c639c447885971dc23ce40048f1d09ba1d8479a850b2366238c443917506c63cf2004c275005e3c14004807e8123010482a84df1e5101fe2d78f1280c7018c6c889f31e51018e1618f1d005e3c1401984af00c63a5402c807f1d7e452c8f88ef51e7a063c35e8085100a425c88785050a0e3cd407f8e0280ff00bc78282c31e3a12bc1268ee111e238e404885211e2614cc03f406390163bd437780631a190b0e3b58f40856714c425f428d849a3b82048c02f1e0a12bc1638f390a6e01fe3c4850523c2464a031ccef04a2095c75f8ee1009e382499682c30652414a017c02f0122018c03f8d9109aa3ca203fc02f00fe024679891831e5101fe031828d0566024403186fd00fe00bc27482550b3647ac75f42b380c600bc23782551d7e44dc12e8ef4851b133479440918122018a03bc25b11fe3b82031c02f00ee3bd402e8ebf04aa08f46c885cf1da1017636a9136805f0174798802f1dea018c03bc25d048e3644768804720a9018e0178ef51e52017479884d508c500be79480631dc201747988e7119de0a3476882b31b220c0c0178ebf00a61b547b591f51eda0864789807300ee0a142558e391d2a39540c5859286073ca41468ed10566364402e82551e610ace02384d503523aba146cf2900ba3cc41248d9109aa4602031c2b31d7e0a3479484d500c638e40348053011d0a361468d90856701741278f3080c701747988063049e3afa031c6d500a601747988cef051a3644159806d0d1a23e478986f500c63ce429d8f4d093e441c1a7888f1c0623a407f87391e690ace02e8f3104863b42146c05d046f096c798409189763ca202ec28d1dc2017478983031b22434c1208ed080bb0a3477080911c7239c41598f1d11a6133c701803500ba3b4411b90d10db63afa11bc8d31c06025c27d851d0bb63cd202ec8d31c06025c26782371d7e01748688f3509f6176e7a3880d11ca1d5439c8f3885670acc3748f751e510ace39a8091051a38e429982b30d8e3dc2159ce391dc23ce415982db1545164e7588f388123024403480731b223b4412084d39dc20a363b68f408123176c75f80531e52134c8f390d10b260a347708cef23563b4411f82411b22024477a428d90a632dc704828d0ede450c69080f08bb7176c76888f11dc21b6e8cb824d1b21176e11e8f310bb61b6a3c4c7631e691cd62698f288bb701a42ed46db8476364219cc7611e6900368b88f28800f001c738800d1e7a288490b833906563bd4971846384ba3642006c03d0db61adc227878d0f0e1e3c3de86931e523bd40fc800d1da2047484a8e95031642c46c84007a3e2483c79e83330f7a3bd2000c5050e0e1b6c25686b7089e14c439a800101b62de4231888d000e00f475f87891ce247c479e47358a621c1c43f88e50e691ad64768f391dea094c75f804501c63cd479484d509b63c1478e85050f7a3cf48f88e7506720cac73892e3007a09bc06d90930d69183631a84ef0c19461e00884968a2f029428b90e88a3306fc32e85690a322fa28a1c2ef20e923de315878f11ee420a88ac47f0902146e28d85152241442619a8e749b77005400881828d7f1afc7e04d1787ce))) (q (q (ReplayFast.packedGroup 6 0xa9c219443b8aba10ea2abc1790f664d5229dc79119c10de618283ab06f10c0e23683030f0a315c9e2871527ce43fa283c38f26d510ee21d891f0cb6141c3cf851d88ba2572283c55d0a3a196c283879f09c62572299c333116a16e228ec43b123d141e21d8507123d144e94f871d12122274289450792860a3448c45058f0a1f3438a8c5689fb22b42c044e38c72113c22a922d09bf1e3488e44dd8cb618fc34244d988a2114c32a90c703d1133e32981bb08aa114c89984ce89a704ec81d44cf916a10e2262c3a526d512fe3c691a2887710ec40b44b990da318a232c63d216d118e27a821888bb113c22a878d0c6244742cf443f87d235443dc89dc887706ec2f285eb0be210fc4c1897d0ca618c421d443f8bca17ac21f88ad08ba194c21c88bd107a4ecc23186250972283c31a8465144512e60dd845508a644ca232c557235d118e32981bb066511762278455146e11263c686310afd10fe2f585e5116a10fc2ff84390c6228da21fc5eb0bca10fc32a8653146510fe45a81bb087228dc21dc44f08aa114c3c69227117d10e622a8451029e16e221bc65f24b110d61fb912a86cf1614300858686cb1bdc50f43638f2a014a1afc23703e90a2663b813b07fe495c144833c869f098c1e6830b053e450c025802a86730e644bf433388a61154434432988da17bc320812f18d2080c73b856d0ad6069c06180870e0213aa181c6411a3e410c085890b1c6239da168d2451412242c303889f1cd50b1e1c7839507122c9203fc3e918de354203bc07700fd0b0e67c81d0858300ac09f814501822f3a159c40103b5019e033845d225d005e00b8f8e854f005c7a24087802e021a14cc01720b10a5e00b8fca852b005c8ec4291802e23ba146c017207d006600b80188517005c7224285802e38fa13ac0171c4d096600b8e2484af005c7114251802e3942126c01719fd05d600b81748497005c1534243802e32fa11bc017186d08ce00b8c748463005c6e3422d802e1cfa10dc0171b89086600b8d9e834f005c6be4111802e3522072c0171189014e00b86b08057005c015402980a6442200bc01701ca00a40888eac8053250400b802881cb03946db81a681cb039400b84371d95080e018861d25390806103827c83ff183c0f841a7802e35fa088c2e91c21039600b80291b6e039207fc55d0d0d0396100801703fe36e43a586a50d3a1c1426f8fc281c718ac06dc64d0a9e1aaa05ec58d0bf102ee31f8680812318ec2fc4029a49600a2045c4fd01163ea411d8de68117095411e8daa810b42bc80b407f908a37e203dce211fba14247f340778fa62114271406d9d823ccc11e8ed280cb08e47d540639fca3e6c11e8f6880c318ec2ae85eb0cfd01663c791a2807b0ff46cd402f8cb6380464840258bda007e3f08f5c802f00bc1798925004a005c499820712661a7435681ff0f363adc1ce8f66802f00940178201002e007c0ff83f7007a1db44f4808b1b2900f601783f7004a0bc44958445082624ec1108438804b00bc1798017004a00f4067892505e224ac1008435087610fc02c820712660ea449d822120ee00b413d8c7280b307fc6849076807b00bc1fd81bf040500be170803d12560bbc49289410402005c00f81ff004a0e8c2188875105240e42cf929f12b6253402c89f1122e033c2a9857b04f61c547608cf50eda00ba02cc69d0d5a07fc499879b1d6e081c75e403d928200f448e82a9106500f620483e905c210bc439903521ee254a01dc62b200500de2b485df0bad00ce1f4862b22c100be0478ea8801b1fd402785aa801307fc015826918a6384c118400781f6017c3f44001805e3c140048f310002127c25184ad09623c4c78e8d9122fe131476e400180023cd400680071b2100360068ed100123cc4677825b04ba09547708ef500763afa003c0011e6a00347688033000e3ce40048f31005e3c14036803d1d7e093c1298ee11dea3ca426484db03523c4c78e88c90a62380c01b93d910fe38e488682c5220e0d9c0328e94807b000479a800d1da201b401980071e7200247988cef01c603fc367804527063b84701821b11f20a6414582590df63bd4789908506be0d3c64282d11c7100360048f31049208f41218d911d7e038c770400780123cc40038ee1001a3b44124823d1b22038c75f400d800e3b840048f3119de00f401d88ed1d7e09546c8400780123cc4677825b0486093c12c8d911da23afc77a8045053208ca000c0091e6200bc78280071dc2096c121824f04b236447688ebf1dea00047018061125238e42cb8f38800300cc677829704663ce40008f1309923ca2000c03300023c7426d8f2880030024798802f00023c12003c033005e3c140048f310d6e001c7688249047a091c6c88ebf1dea3ca402284490352132426d88c71e7a3c4c78e8e390a0a1b149ec888d1c06425c147916306c60ccc7384007806600bc78280091e62001c75f82551b223ca447684c909b63ce478980011e39001e019803d005e3c140048f310d6e33bc00688ff1e721c1c7b6804b1c06387c285887f11062214443910d11c220741b2826f000e018c789403d80123cc477a86b508c500360048f31005e3c14677801b002201cc036807b1c723644789825d1dea3dac01e828f050a380c72a800d1c3d00f67b5821504320c8c34a8697058208bc136835e8077) (ReplayFast.packedGroup 6 0x46dc4c94333825601cc4cd841903760dd409f89b30c96012422a84530872052c0ab8997075a0ccc43687a112023de48418992887304ac1ba813f1366192c2994073825604fc4d9864b097610e44cb8375083e102c22a84511e9619a4039814b11960e04459935d0f42112225dc12b131204ac1ba813f13661094325845508a201cc3348381119622cc9ae85b90f42052c1a8899708933de41cc899286eb04ac09f862b136504ae024837509c604ac2db864b129e112422784530cca43d4466892711321004967850e889315344aa412b825a04bc09f8449025e04ac271844f08aa1144229864b06f6338c66c84bb19b911262248a388b5f10040ea44e3827e18ac31a8a2a8893112450144bb897611f21bac0490b6e192c1ba84cf8376133a1bac4e3123e4d3c1ba92ee89c725742e28449126910e622a84510871133e22984550c560dea224c6310b5d0dd6061824b0c2d0126024813f130a18ac09f89850c96115422883750f424d7484688cf027e19a44c243758b62138c4b98449029606042128374889304fc4c2864b08aa114426785b902ae1122271c13f130a192c20f837509820a2c4b644cf88aa114c45a88690376112630b896c86eb04fc4c2864b08aa114422985b90a6622e40dd87fb12da198463c903d0e6203642a389788517115422981bb06f501262fa814f009213044c4407387d201ca024c5f5029e16dc32584490b620124145844f08aa114c31583e906f601cc2718cd919c606342cd8ca68517052c30b89c083b718ac668908280e711542298099078a0dea024c3fb029e052c02484330c86133c4e440498296053c03983fb027201244e481db082e07fa039c14b029e054c0399079123d01ce039828b12b901ce0a5801d00ea01cc319814506ea281a319c44f08a23be42cd8f0a86970d2c1ac45f58b6e114422a864b0b72423446788a08b6f04fc4b245818222467a27ec3fb082e0a42271c13f089e11446718cdd09fa3362267c41703fe43ea224c4cf027e138c22489ce89fb12ec2fa44e389c613f228bc4250cc2344c89644fda30a114430b849d1e29138e3f184e30893192c2248e6a89c704fc22e8a108893112446644c18296185a21dc22106b504fe356813f0aea138c21d84c10a2e26bc2c084fc8a2f145c34786ac8b034a042fc44fd89821a042718f5d135d130626085b7027e18cc227845509fa16022dbc6ad027e138c08a811b13064b5c50045818b02130427186ad21da1cc428b88a31466114422985410caa03648ee89cc8b03130427186ad21da1cc40dc8517027e115422884532266228c29e8a3289831304329813f0c6606e435886ac8983145c35685b70d5a27b406c813f08a2145c22981f702961304319844f08aa3fcc3d085bd116a22b42c08115023625e496b89f88b6f43b47f987310f4216dc4e346818fca1ab228bc6ad0a92145c31291ae8a2f138c21d8517143215243568ff3235e1e8431f899f03721a0419945178a921ab48d7863f0c7a145c35686a512aa1944358cff30f420cca352c4e3144e152c51945178372268c2a586a4827f04fc4a185170fca18ec32c868509c625842a4868f9fe61e84876873112aa16de22a845108a6194429e92f10b6d0cce22a84510665145e7f987a10a2e26ac31c841903721ac496b89fd09c628dc22a84510f3a1e3c34789c90ca60cca347c43b0cb211443479241201a281c0d083891fad1ac628b87e50cb210ec27185f90d0618f4358451789c610ec28b87e5250217e47ae45178fca3d7431f91af0ce218fc87d920b037e43b428b858c89c71ad435686bd09c5074e3c681d289c71ad42ef84e313921ad42ef85e712fa1ab42288ff30fca43f42e585c7140e053474544e389c61aea35ec1f70b963fca35dc6bb0d7a152435686570d8218fc36146c18d7a10ec4cf854b134d1af635d89190d5a1ad42ef844f08aa114c31f920b21f602bc085895d0c5e143c44d85808d7724644a786ad0c7e1aea224c8ad08911aee32b87e70ab61a12224c44f08aa112235ac6b50d591ade27980528d6b1f9479546b18d5a1f94343894f1232492c8758927017235aa356c13f12851a960dc89a68a6711542288532827f4ab409f894e8d3b21d49e8468fa3ba47e483846818ca2285a2edd0391052427440a9042806f195c01b44d9843200ac23b85a68873055c62d81490b710cee24a84970d2a004423f413f8bb61f8421c84d90d021bac70e87af0fc2035c39e842525da196496f90fd11aa19e40e084fb0c7615a431190e90026008c055813f0b4e039481d413f8c761d543ae84fb087604fc192833b01351a3623f89c489b319643f092df087613622edc6590fc24b7c21d868d09b114763f08495247e176a26cc9470a3a247c4aa892d0a961362346c68d0fc210e470e86790f42258422a845108a625744aa89190c5e19440dc91bd0b6d1a3621c87e124e91a2e2ea86f7068d1a0621c84fb0876113c2288ffd201e11f423d80111c5d16be2278455248a1e4c88e451d8812102c4dc4439887217b43f0851d09f610ec2d7467f8f4222a221cc9130a3a258421c87e10876114448f8f1513de3872199c33323dd176e3a089768a3b177c28e45cf8d2e13e22d7c44f08a23c542c28f068873194c21c81492765164e21282908b0f109414b4585a30e11f226cc0df09b115fe31f8401105e)) (q (ReplayFast.packedGroup 6 0x2a52361c31715020a34568861723ba15fc54a865b0c7e1094360c7e11c024ab48d887dd154e2b8c3ae874f05ca1c747e4445188a62bc43608ad105af0c5c540845114a60fd432d87e11c02387455387a108120e947b78aed00c22b6c37f82d68d830c5c540845315e2196c36083f90fca16de92d85b7154d1b062298af1062e2a0435eca9511f62b8c358c63d0ab61c2228bc3a5275111561d2809888a7145c56883e90c5611543528aed0cd2233481c908308a5145e18b8a8108aa0b261fd91dd0cc210940e087e32496222c69580f905920b3c19285168d4b48bc8488e6a88ab1a9454a84550c5629ac3f18ad115d21ac457186150a9a233435e882920722a9c2a9857b20de02bc38a8151156d1ac622a87e315a218ac53586b10d4a2a5439584550fc62b44535862b0d7a153c56d9113105240e42a9922d015e33d457646a588aa1f8c5688a6b11f62b8c31586a50d632a9c3a28669062e2a0433088cd11ae20a481c887b213a154c821857b245a264408580af0f0a1c545768ac504d64c0423a82848d4b29ac22ec3f50c56117222ac317150211543524579a0f6233222ac6b115a21af422a8ae30a9a2ba222ac4550d622b4435e85490c5629ac3958ae90a9e2b6c2bc88750d770b9c80b4579837220a481c86bb213a154c82184ed015e21a467a857915d91af62048a6b07ea18ac17390f28d630c5c54086b10d491aee41490390aa6410c2bd80af0e2a436c3c68aec8d6311541fc8317150219842db8a6a8d4b34cc5534455952a0c5c54080d70e6229ac1f8862b0e8a2a9c22a8ad108bb102417290f088ab0c5c540866114d618ac22e840d158a236422a8ab70cd212ee1fb83050752369222eca6b0c5619a4024826107e206e446588cd109a219c4149039213a154c821857b20de042c07e80b501621e143c3878b0e32116455b82bd145a0894562445594d618ac4c78a52862f117418b84bb15e21a940df845515a2106490583150fca3fcc94092a724620a1c1b090668d4b29ac1fa8e01154e10443528ad10d6240d443982e7085d1ac670086b1154d1a96925831689770c5c3528aa704c612ec3f182ef15a20c6420580d90d6b332434046b1a1ee2ba2356c42304c60f7c13184230e8a0bbc26b9081226a1e0437c823122851a96574868fa1ee40d434044bb8c5612ec5538ae9062e098c21181df0e8a0bbc26b9273193e420406c86f9214e1a3c568892f1f291a3e3a2848f08460bbc8408c9f09ae0fe486f8d348b6f10643ed82a9088a47147698221158a0eb41d48a53262e2ada25dc2a903be12ec574445393e22ada18bc5b715e20c5c5688a951c02114c55345b7952a0c5c56883e50c5616dc8b04681919622822dbca95062e0ba456843178fc60c5c20c85b7154e0bc485045b795d21f8c2db431794d62a5418b8ad108ba18e420583f108a62a9c7008af105d243c2229c2e508a50c5e54a845d14d61a0455b88fb15c61f8c57486a5062e2a9c700874509ae0bc457886ad0d1e103c56287b10f5a069c3c7814306363f32356c639119619a218bc1bb082243dc41a9035062e4d22352cae90fc61a0455b8a6b11f62b8c31c82e1090640d487b8aa71c021d1426b8af10d1e103c56287b10f5a069c8378777132a242a347cae9206a43dc55381e901b20c641e791ac8d030fdc3f18ae90b6e4a8c55345b783be0aa425dc0df01e638ea10ac215242e0032241c639104e240422c857a88bb195457444559c022a9c1738453810a2ba2228c66111b22b14212838f08a200bc70e87e11c2a004c64b868713a62b8c241855d15da217456d878d112511462f68aed0f1a18c472587c68667098c65e432988ee4c02145c85f109a101c17382211aa504ae37b8680809301242db862d03721154229837b051604ac02485b70c5a19341948a0d07ea11745178333140a4f441c7840710ea21e45f8807f1f1620a481c889f0e2a1e14057909d0cda042c2a48d59143a4c0486d847508ee13cc27a829909750cce97b828a86530ca42db428b8b6e0124316845508a606e4199837a825716dc024862d08aa114c0dc837b0c9a0a2c4e385b7009218b422a845303720dec32684190c9619242288a33025607c2145c0490b6e18b41454681a14e127403a81ee8c670f9c0ab86530aa9113e63c85690cc207bc22785d68beb102c9b54547814a00aa299c7e321f907d632f821b03e9144e1f193d089c7030c064802a899f330c28743338c9e19344e343298c960cca09fc559065101ce1c1807e809304fc0248072897719742b48425043631e40fa9355089f17742f091f880e701cc4b044498c9a26fa1e0c395080e0262039c5b7078216dc48f862b089e114c30b91dd00e602bc050821b0192031c4a78513124d01ce2248073233e2572224c65d084a418c8ee807312ba15a4605811080e7114430b807308ba1f8c4a144398f6631c2199c64d146504962b88171024a41b2145c64f051504fe09f89b3066626241e0c64f099d0cce4d3813f136619344508049135e109409f89b325da25a432683331336114422988cb11ae426c43d84390e62151c06c9169078110e632e8d4f078327fc4cb437587d24f42199c049135e114430b812b8fc601ce8c285cb0ba2403a024c13f08aa1144024812b1366192c1ba807313360ccc4c484170c2e052c2dc8439116a0f0481c87cb0f1e) (ReplayFast.packedGroup 6 0x197421c45a38c5a189c5ba416b8bae174c0b591ca8b2711dc06585268a6f1dc44bd4493a3ce0a821bec1670cbe1a2c8b643658b96185a0dbc47309cd0316327866b06fa232c7e88aba815b02b4062802a818306dc5348a5102262ad2027c4010cba013c29b85690c8623ac7c185e317d204bc0b688b503ba03040b0917d0baa0d9424981b1111a0eca29bc04f19ca14dc1bc834d02f718ac0bd4537809e3394200902f272e1fac290c34d053619a446588cd11ae40d481c887b11360cdc1a8c38f271d0d36327864d14f90cde54e90f715990c46131918e85832aec5558a7504af102c8b3417b8cd218ac4669039117e44946a841459e96102c2088a9c809f197420081bf0cc6013c2b4864311d6188c0a287eb205e27c489e8433056603cc47482c1018247a427c8d4f0d4e1a5c13382c7076a0c443cd8ef11c660f7c77987d502f63ba42af85e1092646720bdc5370f1e2aca0a2c593009f1004315817b0fd640bc02787b30b5e0a6c0a285490cda232c46690352072226c327814d081e48040f441458c560a6c2d783b925a21b040a28ec7069a3ba20a2c5d92782397453b410981e63cac71b8f170fa2480479293c10a6e29f2027c17b08021fac3318145209240bc027865d0002095c2fe849f02120d246a790fd083e224c3a991270eb2148427291eb0b4623143db877b1d221ea478641098cc6013c0bd84010fd6051412b85fd000218ac817865d0b5e0a6c1a983510e7e4dc4084822f1d8904262008337064e075421981090c22082c24985dc8e7f00041dc873f0f6e3bca14dcac115762a6c14d8a74918b3cbc75e82551b1d0a6e06f900684af03cc817866304ae38dc2af829b1e2e15442a78ade828b198c027865d028a23a43ce88c51a9e1ecc892875b0ea6175c2ee8edf1e5e17f4264825b1b1d1b065708ae714a22a94561854d0d8123163ce82c7076a4494779417b809e185a0b9d35f1491031e1d29342809f1974200814b018e40bc2d78d4f21fa05ec0b9874d0eb6082c02781d48b5f18ac46289a114fe28fc72e8a7482ef1f7c792840505723d2c5384171876a0b1c77540c7880205c4063817902ee238c8a188d50b5e013c1dc815d123217442e5891d1f4e3f841228de4923b1dc43b6902f09d21fbc4d48e4d15a9246663c875b2309013e15182a1009e314a2d7c0c70b5d245e3278f6091ff0b1c1da8ee88e1b1c3447cc0a909f123a687e88ff058f23e41634593880219742c942c7858e23a247cc2c711f1244e2cf8ba291ff43f41da8ef691fb193c5e248f9874a0e6459148f187d223be32686a491db165c44948e9964e0e7c60648e58f1e1e3460948e3884a1c8c3948299002e1d3463c48e185321cf438948c594ee2b2c55d8acd0a9a0df22ecce071499095e2ec88b90926095c15948bf959e491455648b5916a2fa2446c401025a383c44648b98c22399245ad2791a4d226e53f859f14ed21c61ec887091270c141bf40ad815a00aa297c5250a5e14a22c1c78d0b0500e66ed891100723faa063c0c1018d0d7e210835e85a3045c168421b88ea4f0a056cc530159031e063821a8f0715bc3c1488f91ae21ec8b3416182d60582446c1dd04170304105488982d6175403781ac828b10043088571056610cc0638144853b098c14e48878cbe108481e81f102e208da442c6270c522f1a441c793178d21fe1c9925490a749dc96889bc909f27c453948458f1a1e3c5d747eb85de098c32e84230e8a31c43d587af0fd505860b0802a823f058408f81ae907f17a4015808725c120ce326854d254920be2a68acc853b0bbc14e4821870e31aa12bc0c104ad207611984d688c70f0c943420399ea00c41018fd508c50b0e1f382c28417031c01542098412082c349400f9042003a40ac1170325204e2fb8fc28f030be41c4928686db0db43c0928c86df0dbc13a480f8bda4b1a406c6d11e9d202e38a8d38901311dc2d5480585de44d23f9c78f0f1a309a3f6cdad18451fae118913522850dbe200836e8fd34d3c13a47d385e237423dcc7e325bd16de32785b68e3f4af431146938e3e1a4a3cfc74508460bbc131913502a11e26848929e8eef17bc181476387f24a423a5c829206511061fc82f308811cfe762921d1dd91ce61f986a48697102c1c6814d03c620e441b9035109e218c439834a809308cc8c240078092001a07bc04901ed08960248224801f0124007469380921a4a39ac0490fd51c7e02487f28e1f01243f6470988e616aa03bc0770fa51b6e21081c10e560ff413182ef0e86054464e80cb0db51c1e8f687ef1e851c0631c81bc8df70bbc63246f584c60bbc21081c10cc231c43a2874907be42043c0836d0f691ba61778263080210840e08743193a358436dc22d1a4a469a287c0af08be143a36acd2505a6060a1e0c64d07811b3e3268b3c8d8f11b42fd93ac8d8b0e7c47b46c3993a393a360c39126dd1af61c68c928b6f19345e645058a0a1f2a2bfc5f71db114ae315852b12dd114e3c692152459114605183de869f412496080a104950c5e118834e855720d441b87f110c60aaa16bc11306410a361468ad108a60c5c16b8a6a862f1b0c229428d862e2a04229828d14d61af422987e5062e2a041468a6b08a219241fc85b688a71144578864d15d1114618b8a8108a62bc432d845114d60a3431f8ad1084a185c8ee857f0d82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424310862b07d21bba310c6210a411bbe87890030c9a15f22c9c74b0dde4e4c31485930c9a185446b887b21ea29044ff8a888e972b2c389cacd09ee2a2a377c1090dde193431583e921e51bbe28b8a4e8d83276c5424621a72615342c9caa305ca2a422becadf0e3a2a42290c82f159513de32690f481df098c07743dd82f21ecc2274309805a0c241ee4365a0720d92248d2cd153111c69668a72887f492c02743d795ce2b04533878115650e86209891486cb497c3a5435d94b6044c54c433d84b609047d5432b8e7a08a218bc64108ea169a117c22f24ee1bbc3b941a38346255a183c64d24a108a620c801681df08a418380ef07bd0c3631593c086131c544014307861a08ac18b423f9d923b6411f8eea85834d9449b42538cba353a11cc0470086169a11ad2cd172d07d68418b60838708d42ea4065a1063082011c023002a4d140fa406380c6019412382531ea5063e759818f04a608e47ce418f9fb608f47c9406580ca3e120bbd1050ba503760c78d7481b739a4793857d1df902b627780df06b9013e02780ad01ba070c53080db0b5e2b2479585e3012605dc52440db815a036c0278a610c560ff456582c114ee193c56686151196233481a833705370bbc83e417ba5ba23320a2c0df122d037606d804f028a1d0c32e8c7101ba0bbc13183fd0fd605ec18c42678cbe059c1af425981be32a20e1c0ad009e29840becacf159a0fd44774145815a036c0278acd0c56193433488cb206a0cdc53b81450d8105ae73588a5115504a606f8acc815b02b406d83fd0fd602b413180db07fa221c10782ef11c60a7a056c16b21fa02b431581290bc605f20bbc0831b2505ae0bb862b01b605140b54177809e18ac06d86c102d70d3433488d710f60e8c218938f26d904a687e852106ca4612062c135254102b6062872b01b63cac315865d028a03cc0b5856907ae086c2c980dd0e4a45ec2e980ad029605dc09492a082d70d3432e862b0a4219a43d98d4f119a00043a9903920e635420a2c65d0e560ff48ee84250c2e4d14038913f23ee344c62982110546037448c4109880e102454d40c59e56042406d8145018a05ac2b481350cba1eac3d787d1111208c414d829904ce1c4c12c861309ee4bec239816082d722fc062c10901b618ac21f856922da0d3432e837922fa052c06289a1239d031633580c511ae29c49b68d04828b042431580db0cc6157c4628569026a1974672888902d61ebc864925902963c5c0a287a882d70de432e81350ad20ff48be85d302d6428c88287df07a6070c8208f630679070e2b493731d723aa2084c1091e5505f61dc8ef707424d7a084c0db118a15a4027862b07fa1b040e187b30f561f543d787d10462042414d829904ce1c4c31083df060e0c248c6817d04b10c261fe8d1110e20cac9d6429b84221c0c2384259a3a6099c389861309ee096498c802a8213198c2af81090535070e02780db118a1b0432e85690c5645ec39285d3029605dc24881c3060a353c39e874d0ea60c249d880528613084423841c387fa05f485c90bb0772008c0e183090da60d049bf8231192a1e141ea840505460b8430f417781e6472c8bf8e3702ee3b22462c43f117f013c31580db0d821ecc290443f8002013c31580db0d820d3433488cd11ae40e443d843f11350f5e32e872b0c8215a41fe87710ed61d641eb87df01ba08443cb930287af0f541eb905f054503763e880dc84371e5c10d47258ad2174c03c917a8583036c1fe804f03820b0406d804f0d83197c1fe91dd084a238c9a291f72276418c6488c531a1e0a8c05488e1123115e61bc8bb48aaf181c7354463880e102460042c184c610843a182ef193a08b416e817b91c6345206ec7250531036e02780db0c5603745568a61159a05ec56785790c9a18542d78aca82f7193445f932681bb05ec06e83e30aae231423188cd11ae20a443d8fc10a260b041cc89dd02da28fa231c0db0c5605ec23180dd0aae231432686150b5e36b453d4557918a0374231817b0ad218ac06d88e91196233446b909b105221ec7e0851323ba1b0406c8a31090a155c475c64d09de153429f48e98c9a18542abc5e10b5e1e3c0398557157d231606e846301b605ec027864d0c56420c636890b0216227c950861514c9037623180db02f6013c3158a5d118a29cc20583e7037224c432685750b5e1a04558903509de185433781e910da233446b810101ba20a443d90ad01ed23160278a5d08c605ec31580db0c9a17842d78ab10c2a235c43d89910aae2aaa231cab308c636b453e4463809e299c55980db02f617842b4862b262e1e3c527807322da1ecc560417b809e118c326817a88c7299c5738ab3264e20a443a8f7708c6459a45fc829119a39aa449c93d245916be91e93ed2541036e31585af15922ab406d8acc8b5f18ac2d785dd11260d343d4840b20ae459a449c5af0bba197c4498513117e153c55e8d4f22ce1d142048a9e917f2b048b384091a9e1d1455148938bba22364da88748f5329e42a78a7c8d17298c2a78a668bbb2abc2a78ab28b5f013c31585af0c9e102c33588d710f6459c315864f081629741f383a3013116be2ee804f0d1616ba39fc5e306f91b0697b8a468d1724f483745dd809e16bc539866d11ae21ec4c892f7155516be3158a5d14ae299c1f183990c9a026420392988873) (ReplayFast.packedGroup 6 0xc1a1aecb77182a186c35440218c5200843258669119e208c466882906ba295c0de8a7286bb0dd41ae9338804300842db87ce8043232c4669035105200845d88fc116a1008631480210a9a2582010c64f0c52008487b8961970606f461249478de21b0a287c269128d077632181dd0a1e16b24aec64b081211524adc3d9079e0d024abc4ef1599255654589db14c124ee3148665119a40e487a9083150d24d62a6929f152111363148669119a20a42fe90f5129e113452c48fd8a9a4fcc53347b982a61e9c2dd402197fa00845b5468fa53e2f8a30dc54d18850dd620890d6809f0dd40278a4c890721cc2418c508783193447e404f86ea013c1f4893b0c560f02092c5690c35013e3dc8375009e1a3c21f8935087230ac1ca865f17c206fc31583f318e21e8429088f71a4619b46088c3d119a04942b4864318ee04ec81c861b26161f2c052802b0f0a01342d649358f720dd45de87b906ea24ec31593c118551a3e1ba8a6506ea10fc4aa89350d1e29ec97b862d07832afc1e08ade92ab1ee41ba8aca8d1f0f9c316864f081619a404c868f1e9524d61f283e716b523a653d90f9157d20560de8ab08e272d2c0de8baa8b270e1c40a43758e26176421f8713009e164c2a883750c9a293a389c7130a9a013c2a88439126a2b04290871d1cad1c4e02784390e2610fc47483e51006101c560864d0bf923a621f83e911d22a22389c55112aa09bc38949558aa210fc545495387ca0f8c543494f94b206f45434593a5ee164a474c4071005164e4748a3f009e193c4748551087210fc2ec83758c5219ac2c988d710f643d41ba8b1091d323a421f804f0aa229dc53783e5087229d49e8904f272923a60278551087e18a421c93c10c9e2aec20588e8929b420c5c34947883644aa474ca8911d22aea4a1ca57017229ba403c2e1100d1436230850c92834a7c5ab493d8f522d3447d8b90927710e4027492587ca2d02424c3bb1dee20b61cd915e8f9f18a433446e18dc202da3dcc04f0aa319743dc44cd93e22f1a1c8c14d072a3eea141c3f30e3a276c05c8827105a1f3c433884905050c062a8854d15ad0af61c8843a809f1334550862b009d04263268738809f013c266810914f6197c4928adf04c20fcc326888b05920cac29986690e6229943598abf119623340dc840d109a219c414903906020af2084c4cd009e104412c8108926f2fe40de8b64857b0bfc9dc87cd016202d438c8279044a0af2084cb370fc64f0408444cd926e1334027854d0bb223ec94f87e314ce240487e82c9206a2b0453e834d21f124de26689358a9a10fc54844cd887e1334499ca8521ea193455145fda1ea2a22266c4cd087e013c33688cb119a40d481c82c90bfa43dc9ca45fd869a178687a8a90899b10fc06a804f0cc624cc2f085fd0cba1f8c4458f1f0e9e1d5426d84cd0eba3b5c799825b1b2524ce3f18f2a925f3c5c3b88f2a8bc3198c2f0855f0fc63c7a496d08317591c4638884f892571e5c09e92928ba74a7c5c241c38386174a360c6c114b524a653389db1521249e68c8a5a8e231c441ef47a98c9a1852347c18d13150a2e1c5828a8c67103c319402f884a00ba30ac6290c290cae3f1832a860f153418340678dce019a144c3d9051110d62098434870710fc14642b587060ad22aac40b0aa9145e204840b173d013e02787a90a2e1a3c6028b37178a102432788e28d1f013c3d4868f0a2d249621f8a8e8d1f1934492840b11c619343478b1e924b2c1c5cf877b8c5610243bd491f874a102c48ec62b122b0fa404c48e987ca11523d4c04f149a145c3d48ade91c70fa4419c62b08a91ea63268783077a10242038bff0d4a0f7460347838c5619343bdc3e908a91c6e20487178c5a0f9c04c404f809e153428b843f1546231454846d7871a1ea2333d29f1625145e290804e816f410c3bd80b38aa615ec05b80b30e2e1c6c349404f8cce013c327862b0cd6235c43d83a3271d042687e8c30809f199c084804f160e20cc5cf404f8cce04240278aff07d218a432e851710060b843368407119623345cc909b207243f46a787b3122608d494f87cb0ea61cc43a0873d0e9a2e842b48305170a1e1432684ef0f0614f4029848504221b5c2e9859b1fe923863268ba0809f199c0848833118a013c57e48c588122382448c87b0fa9199e084843f14ee193c3338aca86cb0ff41dc836490e319343278bbe828b10440a2482f868a1c544484593965e43d458944f78c52189c59c410989ee04242c9862b163e3014326866b119a235c81c887b13fe2ffc1ee92348b2713dc084804f1066102458a8b370c560f941728ece89ef013c084882f09ee2a8c314864d0c2a232c46b909b10f6164c87a887089ef2c3c27b8b20905f013c0848409105e10244628b1711c30b9438e803a918b18a4326861511ae21ec3ea8a40917f4a7c5a9488987fa0d92438c9ff17a520ce204882f87d2200e1d293688fd727fc5b147d588120b9462847a987ce4c92333d0f5151504260848c3b0cda233481c929f009e2f8a084c62b0c9a199c33588cd2072013c0848be1120a30f23a5c64d0c2a43d446689b517b504261ee81088ccf18ac32686671196426c08485938cbe353c8b487310b251bbe1f290988c43167c84888328b270364183413787fe04dc0ea405588e60152084c43f021210fc2c941098a42)) (q (ReplayFast.packedGroup 6 0x192c1d288e3081202dc5b241bd837a12ec315804f00420ed414690c1119e1fe441188cd207220a432583f50af60d7428183a508aa112c2048459016e2f52281c02115951226244848b0d250d76182830707fa0d720dec62b009e00841da828d2182233441481bd18220fa425d88cf0ff2208c32583a508aa102405b8936897718ac0278021076a0a3486088cd105206f446590350976008486088cd207220a446590350c960fd42a9857b015e1c5428181510a2e2ef45c782790895145e9d98aca8a07430446590350c96140c5de851708a9140e9d98375180512ee60893b30e25112e1d29248876b18ac010804f0896430446683b5060a0ea453283f711850ed6315804f0042112c86088cd105220541da40278fc60bc43a28026889718ac5bf8c4f262e193433484bb18450f1620787a708950ed60ed8b6e86cb40dc37742dd904e0b7441542ed82a6053c5d940278632237401342dfa54602541e7836905b10b7645781b905bd08d63c9934a83bb0e341ad40218c52013c010828d0327192c086c7890cd1015e2248bcc8043043402b8021009e064c14686290c9619a406883a5119e1fe433083e903b61a940ee874518e21e843e086fd046a27c454942358c52192c33488d710f610c417088cd20724d3438a87750a9224ea0eecbd113e22f620c9c6290326192c33488cb119a40d444c9039276625344718b9107fe0ef41e286a513f613bc2a68b930f0a21a409d81dc83272e542db891e821b013c01080570922043406884010dea0084325805707d21a940c989f11549064e0ed8a98821b1244010862900ae013c3258669119640d49d988cd207210040df80d10326244c4f8823481a3192c3bd405781a200841f48629009e0b74146864b0cd2233446788d72072208c3fc887b1aae17f402b83a5117e250405bc66118e21e843e0861702960dcc1b5819504923b1202bc02101a2013c16e828d0bfa18a43258669119a20a4669810d00ae0e949f986290c9619a4466882913b6233c3fc90390cc231c43d087bf0bc2248c8ee84ef0f0e036405990b280af18a43258669119a20a4669810d13b606e446788232072232c459909b17ae27441d284ef13f621a43c385b30166065447585bf00ae1e8c05b42dd81a20084314804f05ba192c33488cb119a40d441493b327110b7617685b70a9a43d448f8b9483eb0ff441d40d181a20bbc211874504c60b6416e8629009e0084146864b0cd2233c41188cd2072109c9a6871503ea34cc63c88fd1a2a185c0a58373076a0b1c47f8ed5032a1dac12d8eec83eb18a43258669119a40e49a6871505de1d14211826305ba03644659035276607d40ed879f168907d6314864b0cd2233481c934d13f6232c81a93b3105241f49f9902b274206f41fe810d0a0624b44dd90b30f0e02ca068c629009e0084146864b0cd2235c43d88070c52013c010828d0c9619a44669039269a1c544fd87850c36070446b887b0bfa0d943f581f5007a167c183826516d23fd4150813d01a10d96314864b0cd2233421382930aca0c1c1b245658c9606e43148669119a40e49a688292742140c1bd8565205604340de93f3119e208c46588b321362fec4f385b301660e940ca85bf0a7a23ac02b86e08bfb18a42fe461b8c52192c33488cb206a4ecc53885fd87d22572226c2cf04da323c0f7436d8cc21094681429188020a42159c265007a323a0c9c26308460bbc3a28311210244d41b682b30c1e31c2010c021009e064c31486bf0c961132059c48b091202ca2d9c14b0b6607bc06c88ea889b19a44669039275d064e010844d0325164e53489db1525113616484910c52192c33488cd207220a4465885f0fc64cbc49a91850d8211343d081530579064e0c9802109220fdc2fe41938042013c2c9861b0d1e1afa093c10b0272049c0c9814b06bd1afe5f3844918851a3e314864b0cd2233481c868f0a9a18a43a5461b85920fec027828d0bfb18a43258669119a40e44659035272a0dd40f293c101b218a433488cd20721f8c49a85fd12660bc43a288dd2639164e0108629009e0a343258669119a20a481c929f129d0bb65fa88fb170507762b081dc80430084176924b0c52013c55d93c114ee070421286610c2e418c64786d5192105162a6814485db0084314804f24960bb4200828d0c9619a4467882315762ab40a993c10b2629dc5678291884a198414842ed851a298435f8aac8043008417684ff85a60bbc18442ed8042013c176861b051a27c4567852109fd186e1768021060a0ff4314804f051a192c33488cd14c22a741ba8a77060e0d7681c882919810c1e1fe883b04ca107c18281c11a5e0844107823302ea31e447681ee85db4f6c010c629009e0084183840105da12443258669119e208c55686f5080229dc1cd93390216045c2198643159d0bb6200826305d90c1e314804f060e0d743258669119a20a430d43078042098c1fc82ed85da1d143f1928f2662123c8a7402180421244183839f15591f3e0ba8616860f0c1c314864b0cd2233481c862908e11246027828c8043013c0108491051a1aa60ed8aac892318a4164804f051a192c33488cd207211c6238837509210086314804f00420a343258669119a20a4183861b94c206f4556430787f218a432586691196426c33081db05e61f8c445928f15664614398836b1a3a) (ReplayFast.packedGroup 6 0x4a7c58b46cf8c8200c42368cf50c3a1d2c2d64567a45e2c6222ed03910520fd42a9909d0f9a02bc08587151e5911560188cf50c32344a1bdc38f06f503863d6918518f21d043a6825d0f2a03821aec8cd089620a481c84548557192c367416f82de474a0bcc42522d2094c3d9817911d900ee01d8a9900761094330845d087e0a341558a431a36296c40c88cd11ae0d7443d899115350aae32583e90c560aac86086a51536233455289f106ba296a22ec03b0cc210941f4862b150a11745218aa31a36193452d88fb0d4a2a8455281350ace0a3486088cd11a2235c4149039112a21ec9d0828913f602bc38a84590f0a33d49808431153e117c39fc7bd0a9e22022b3d1dd0ad216bc39f445d87d218ac551864d0d4a112c4508aa5119a27c4414903914b6115622c828886f71e9c6f9403b80760fa43158409084a1984559864d08aa1a945228ab506f6397c52e437b87d22acc32686a5156a1024340909b0c5611545228931037211745438383218223344688099105240e444a838f20564e8414489fb1556042c05787150f0a1e1c3de816503de036445d8ab109de23ac1bd8567016522ee5598c7d26022abc2ee845f1103121c25a445d9566193422e4437a1820a3201dc03b086e10fc146861f8c96102407e44379a7610da25fd1f7228910de204843705ca22043c18a90886f18ac25f89f115ce1e0c52840fd8746247201dc40900760e0c17388ba8077109c99583e90c56109c204842f0c3e21e43c2889f097e1e1c860828d117e059c0f7837911aa036401d8a69026a10da01dc3e9081210bc43a882910e6187c01d86b90f0a109c0dc8ecd2742042c01a843715262b0c13087190162341c43380fd044910de0b385e3086e16ac25e87f505ea442a45fc62b21820a3432f81c1009e10948ee8c910152486c573864d114122ee32580cc90a32fbc51d44c5898a2e0241dc6630bf63caa40ac44915450abe2e2939b25810ab63168d168557192c20383e90c560e3404c41e38376053415581e3055e0ab4958452d85f210349a4852c89971e3c3df88f311ea22cc81c84ca8f5b1ec43d681a704b907ae20881ea900f106c3a28f8d167e0b62241c639090641ac9618f8a89b3190426c47ed8636454c36587728e774acc90687728d6f1fb47aa86fd0e7648246d14249849238f225cc6310971097629390db08ea1ada123c40307bd09164038245048e09746d542459f5209146f348079fc6370c1248f98900337246ec47ff80a211fa3f9cde3203e09247d1416182c245ca091c30b024649ba3c8c7f110c221fa190c79102364c9c84383208fdb3ecc9068f54877f0efc40047eb829a0e549e946bd880e1af23e7c99d0ffe1e223d1c5270a5211dc27a802a8ef74abc8ad41499fda052464d436586ca43da1c5c38b05161dea319c3ab0c650b0e31b82c28f130fb499a477b90e6240a319c30523a904860908131005507f61c7863283f707ec0fe88668eeb1f9c8768ff31ad6172c343474b821648ca2c1c3f507e62bd22c0c5630b0512e62b184b8841f083c01541118ad2177c31d865b10fa43bc0748887022234f42c040bd9c0202f2389c6510b3e423c82d46e18e3a1b8494f45e18ac6178415f46f385d20e8c21546e198be24222fec65125d509c6138886e85bf104c3f1874505be135a281c5fd2496140a360c7e71289140e2fe8a55149a4adc3f385028507098414143c9879243da2feca551c0217f235fcc1710e61a3e20482e70d1d17f62fe8a488d770fd47d745fd94aa17f452186c10fc2102451f86bf230a035c51e82e70d761e84398933310e621d4522884d10be0d746418a468d83290c1738085149d1afe05e8a3e8d27252487b460d907a1832347c38b085108ce11988a88bfb295470085fc8cf30f3c1348caa899b133424a461b8d9a438c3bc45fd949a290c52485b3148102f63f080d7230a10940e086590c7e137433c855d1a26185c8ee81d70b961c3405e45e18b7622ec42845b388120b9431a90c4843f3e944ed415b8f66087a007c00f02b5159618283448a2f18dc9d0450389764c3a266cf110de645fc16d44bb947a02e4520449183023d6a07bc0fb01ed11c61c0938e8783052c3d98036804f06fc2008310804300841e0804f051a009c31590c111ae21ec55f89ff15950f060278137078219840e083f708321f8c997888b0e8246141b686c287830084013804f051a192c31590c1119640d447443bd8c56435a05bc7a711ed009e01380b7026e27c4315804f051a430446690390042167c5704027804e140a144c62b269904de010804f051a076c5584065913e2282013c0270cc202dc0df91dd07f613f40328305075210d405387cf262204da032c04f0cc617dc010862b0f3a3c9c3f990c1119a40e43c68064804f0a2401380b700420f041de8bbd07d21a9426643bd8042009c1e0804f051202dc23889f10c56435c1de840b0d4a30f2238c91f187d0a2601383a9016e06fc1ff8d9b009e198c3f182890bee0dfe1d38fe0843f107c3ef821f06fd009e010804f004e11c431590c1119640d40de81db27663042238cc3f076b1fb45e440278042124431590c1119a40e44659035037a079406c802708e106f60ed8baa822f06f45b7811716f906f60898115184102de010804f076a0a340de8b710c564304465903527662d2c46787f91046))) (q (q (ReplayFast.packedGroup 6 0x193c6548f4b0cd2229402f41858c9e04765458739159d00d601d8137019a0ab428c80350706231402783e906f22e249e88879113e24f201ac0cd009e00ec09b82ad030a15d428c862b081206244e18b4b06f22ed41c78f8b006a0e0c5c7403587d24f4443a8829213a00d4204838f0ed21e1c83586b910e6217c42681b904c20b94241871901620bfc08e822510360aec00387350f4a0d6a0c2c5190812013c2bc83790c3a09645e58185177118765a78621169915e60278bc726d60e3c2bc4519809e1cdc28c4185871e0612156c03b14ed09669168907115e1e341fa862911261a946989236819b0a3409b82ad02b6096430e83830c5603342b486410bc60fa432790070cd2458406f88cd05ca1aec5ae40cd8822193c31580cd200e19a417280df119a32c45f9461d8b8a09622e9c62b0c9e401c1f4854781be1a945734259870618ac208864f200e19a406f88d71122238c58b415b855a04dc12c89f1070618ac2ba815b0312113631584110c9e32a43348f4b01be23345b98a0b10520fd402f415b8cba10443278ca90cd23d2c06f88cb119a052c5988b7317c621344149039278215ec1308c2d08b2056a12cc3830c561044327825918821ce45f142ad826e00ec146854714ee27c4204843f1fbe11341a682ac8a8f29dc28cc43f1fbe405c43a9039113513f65858783179513061f988710d4912de87882ad124912d687b883510521164665415b860a056a226cb4d0c9a03320e7c6bb222504de0628a98819f2a8440a8a84818b0314925803b019e03145428a71026e0ebc1fb81cf07e6193c0dd862b0cd223344149039118607443e682f7060a09cc54d840f0fe1073e4f58a5a826f2a143278136818b00ec06780c5039e2a721aed06927a1073e32780f7881603f2062cb9b01ee031447088a0818b03145a181350c560fa446688d111ae073c4149039112a21ec1fe81d113f60a242e993d1170a02bc3c28715173e2e645d0827918fa4c041bc8431173a117c39f8ba4818b18ac1ff812d0c8631dc0e790c1174a178c2b48519018a36f20e7c3e9119a235c81c887b13f64f443c2924f173103de1f48ba312261a94486864b10f62e949e8835c80bf017c07b81ce886b04840da40c58cba15a40628e0f037e190c63b8c69087e4c2c31184730a8d0d761bc8b98830b193438b40cf953200ec0678a4314e218ac9e083f708321f8c22283a9153504de1f986a515490426315835d1141033e01d8a9d14e2193c20583e91066290a01dc03b026e033c54c86f11539033e09b84b51532290c164802107ee198444587410fc6461421281c1019e0a3436181090e561d8c1d490cf0f6a1dfc01086630c5643044668185086a296a0c2c64b0cc617dc81190250f8a06149e78aa4830b1a945b441098cc2222c39e87e30592061422640cf8fc60b2421f80cf02123dbc552410996ce2d4c0848b68896b04dc01d8a9c878f1a84991417d8cc21094320859d177504de0be803b026e492c5564137826e05f401d8aad13be0a3420b8a8703821984164888b1a16477430b87e314ba1cf43a0814b230a2acc64887a10152325c30e825108922ad43208ab0831f1dc43b6818e826f05f401d83c7026e29143158a5d00420e0c32590c102d6232c46688d1156a22cc4149039112a42742a990430af6042c05787850e2a4c0422f846d15662abc2ee8487096a12dc0c587b70b7d04de260902f026d0f1e330817d0076070427e8a45155a29740108f6f156a2a1c52e83f10c561f8c559864d0cd223344149039277242743e683c7015e09ec08587150f0a4c0467a89e508ea11dc2ee8f81222a3aca27ec66102fa00ec5228aad026e13f442844c185922c921e3d3bb20862d52136c12b236a31e20bec17d249600ec1368ce5051a05f433084251a361a4446a84c1084a198409a83fd14c22aec3d3839325721e148ee80d910320e4c110840d1196233c426885f0ff221fc3e083c705ee0aec1a0825b0342445c6d344c18d2219842128d1b19ca0a345308abb159e1e9c260861c82fb09b40be86f1884a46da348c305075605944c686911efe07ba0bec03b04da198421291dd0c2e342c648814b0152339433084251a3605f4146864b03821bc43168a8b15761e9c47d86691596232c32088b320991bc633084251a3629820bec17d0de1187698a922c8a5319044149039213a154c821857b021602bc3c287150a52167630e859c8de32dcc5ac810916e91b1e3d3839308764a5c3e045a38ac61ee2159c5530af602bc405426d84da0aca2cec6410d8e16b221ac8290c820fd435d86cf0bf509b63f1866123ba1094648861703820db421a8c8f11aa0fdc8fb9185088a111c2e587ad18f646546cc40cfa30a035c39e82990e4e1bc41fb8661084a070412e84430a6e033a0c2c0d70e7a0fdc0e08305075210d42ce82cf030a09b429b81ef01c2168a12ec641243615a43cb847519760c942d640cfa4361eac14c84f504ba1e5c91580ce8b47004c98642b38076198421281c10c2e344c1b68c91159a168c21f82b28b4719348ee80a90c2e070433185a3191e366c1f083ff0c5629245308a8b0cd200847b788cd159e20a481c80e127721f3429b855904f217ec76c45a38c9a109433090630382013c90d82430b4619a446690390f6629847b78ace8f672ccc4828b128f5b231c8ee474b966e) (ReplayFast.packedGroup 6 0x17c57c86f315e9050e327816b13e218ac33488d710f6233441488cb206a15d418980d1049e050c62d82d30216069c11f89810449069e3a286410cba43943d587af034e09ac14c879708ea427a169c583213a4f4457c414392e2089457b40318cc603dc0b580190626034457e862b07e62c243268669119a235c81c887b0f9a1c540188b0313e24f445798b0108720732018c7450aa2222c0ad87e30c32135c0a18031030b325c88c40f782d618ac0c28019055619a4466903905a6090c07b87b284870c4c06882ab0cc617dc1fb82f120624a3c3f188130702135c3d08c970c5619a446787f904861f02169cafd239a2c2a0c2c16b0c56006418980d10aa210e4169864f0cd2233446b903910f61ecc327835103090b4e5818b0b11e22c220c2cb2b0e722c420b5c16b0c9e247c0b582c505a627c40c242d382d625bc466862b2782193c162831301a2198c08e8abb0872298454581cda0720fcc3e6871527761e14414852908b21b3c2a485fb125e3b620b5c019058a05ac4f8862b062603440e683e905a607b422586a505d22e4a0e6c019171613045e0416b8cc60064162862b062603440b58327039a07b4334844b067a23341708b4117222e2421c8529172a15642fd84cd25e62e320f6c64d03da10e45db433d8c560ba422541cd874a0fa431580190626034420393d100fe238c4018bf110ea1e14324864d03da152438a88290e8a43941358b4d053211d40e64327803229da0b5c2c500320c4c068816b07d20b4c193843903da1a945a7810917250c9e5a38f6f17710b4e72e840709f905ae4388b4902d62f02162c313260a034214ac64d17210a16594929f1621096e583929f15f9093e205840f164d09363fa8db08487093c12d8f8123fa379211fcc5b27822bea0f6c64b0b6d075698f88cc831b42fc8d241838952402a0b7cdaf067a4d5c7e340e187b20f3c19f40dd831a037200cc31301a2006469940678f2e0c9c002401986ea16c418980d100ce008400c82ef0ee217641e289f101c10066033802106ea16c40e0831301a2198c00c82d323ba03a407585d902de0ffc4f88ca5049a17dc1e2860f03da07543b5855f18e204ac273804d01a505be01085d90cc6035452684bb1bea37ec3b5855f1bfe37f426d825b1ad1038606a8a4d097637ea00cc06706ea16c418980d101c21ba41ff91dd0c2e03a46dd80191ace0752070c663088a0c4c068806706ea16c421081c10cc231c48ee861710fa4aa407486d509f22eec0c1864680cf0c4c0688067047e1dc43b6875b0ece09ac330824302de03841428295009a012c64c42438626034411f82f10eda0dd42d883b923ba185c1628d9d1d7508fe033831301a208fc0b7866118e21ec430b829506e60dac4958806847f019c18980d10db60dd42d884450cc2185c43e8183997a0f3c0c14067862603441ba85b10552198c2fb91dd01d608fc17887710eda1d6c162892f1e4a3b24121834904da3c2c9ef853100cd090e1dc9340847f090c33183750b620c4c06885f70cc231c430b90bd06d608fa121c66306ea16c42bf831301a2477407585f70c96090c1e2862b0cd219843a28c7104da185c4658f250f423c2c0a588b30a622fac573424381d6090c2fb86db055215643b2876b0eb2133479186dd1e4a19846388617098e325c6dd88e722aa120446f8dfd23663bf2222c313265e03420c1c3b9249a060a1b1c33f12560d8a1e2c6630bee3c5a1d0c7a125710dfe330917885ab0b546a38cac80f301e41364375851a0c4c068804f110e197c21081f109f60aa43a28c710f5e1eac2e585d1034e3c8c7928f0b04d61b8c14c84c708f2084c4738efd1d6a425c5bc849f012611aa17fc569215104ee30681ea81a303440ad813a855b316c0ab90351196430430083c4827704ec01a803b147e0ab481a88cb0d350ab662d8a4684bb0fdc1d0413b806a034409b803b028a04ec0adc3a90826455a09dd24b02b61f8c09d862b218223342d881810042198c74b883b02a615642948b4682771f8c2d881810042198c09d862b218229bc46683f320721f2c3e687850e2a167401885fb0126275a10dc7a71d4d056e31585b10cc617dc3f1815b07520dfa0add0c1119a22b446588b30b62198c2fb80210c960604751815317721a942c0821b07e6042c663815a8437192c2b193cf0f722d1a0adcb930b462e22068c137006a187c06840fd8c9603f2068c13701a200ec58184110c5632a406f8b3081a300d409b803b01a229dc0a2c62b06e900d601a828c80fb23ec066403580fa470401a40cd819a29a209ec05f03cd033639c8a5880fb033401a803b026e013c21f84110c9e198c20c87e30a66197444587db01e6214c195807d0c5604f465483f30a8d04f652093c11511033601a91c1019903b65378a7f069a1ce2066c035007603cc21f804f0cc610643f185330cba1f6c46d87a10656214c03e8a3f019a29ba03ec3f70ad219043cb8475043648f484f85c709a2024c09e807d01da097422240cd87e60e9c6918a7e806b0a3401a815b026e033415682ff070618a40a28a6706b744a454842ff809e1cdc2e942ad806a056c06682ff07060ab20e1d0a303850ab602782ad0aea18ac09b84110c9e0624340903503d219bc87b83e916f6286c5f6805f20d21f5217fc04f0e6e0ab632783e904b31a94570422587ea)) (q (ReplayFast.packedGroup 6 0x12da0b5c0530626001401d803521820314465885f001200c409a83f7075e28b41a08b8905ee1e9c43f405f8e6e0022029c62b0062002439b8313000a00d4325866911ae21ec4668829018a10447a588cb1952037c02980310aea00240c4816b08220c4c004818916ba0fd402f416b8faa1132029c62b0626001401a864b0cd2233481c80c5082200241fb803113d615d40c48053249e1e149dd8a5912460892029c4111e96055c0298939044900c61898005006a192c01d80c5006218ac33488d710f604740b58fdf202d04768e0800880630c4c0048005018a00d40c781cd07560c14018864b019a04740e5878519a9063e315831300120ebc00280c5082200c401a864b19523d2c06f80cd02ae04b40d5818f158107360e68627055a2b0a0e6c4110c963d2c33481cd02ae235c4488aba80a710447a5815714bd00c60e38313000a00d4325803b0062014c1f886a514fd014e18980050076014a018c62d0626001401a864b018a002420881e1060a0eac01888191e96233446b814b105221ec9d587d5021604741fb82c08063071c01888cd25ba2a4a0f0c4110c5a20647a588cd02ae40e49168ac2839b10447a5815715110716414805fa06a06ec0f481fb00bd06ae9c681aa8363167c56141318d4a2f92043c1e10a7216e203ec64f0cd223340dd83f50d4a1384112405397262d041fa82950d4900c640c906116bd0016098800500a600c44f8819e80a704c4002805300fa00c4315864f0cd2233481c88290aea0c4c004818914c224fc0689043044a1e14207845d07562aea03ec0090c56295c5378a7711f60ebc53d807d119a0d34334407da07211743c2814280a718ac09880050012067c1fb83af0362193c33488cd11ae193c06688290aa602bc81c81bb07ea230c84e857b05ee0c140858715010e071403e827304b221bc293840f0a92014a0e2d22d152506c600280ec833f21c408e418f825a0ffc18283ab25c505ae5e087391715050e82193bb168104c63158143074604c20a1c427000a16541d1843110f20d349ee41318c9e102c48a4121809a49e2043c7f5101a0d0a02ac30502d201040904053904a2b0a020c1c50a1d0016004800500a64b04020827480a74774018823f001200140068c8b0cc2108488b80e90242014c0b381790362050c3d78041008e011490c837d1aca04c44d8913120fe21743658d39197a34cc0c78521074636fa029c031000a322c00480e9024208fc3d0800d0cc2108488b8055192e0b548fe834313621e143be885d0f6a08b469b874901ae08dc04385370082011c742818f00a6148202acd0b0011014e1808a6507464ae2006c19f0c2d001633084210012014c0e6800507fe4b040ec8ce5025a08fc13a8617205a325c025885d217a0d141028ea8800b47740048243047e014c0e6842101d203ac6578121000a34dc11b800d042605ac2b480d500aa0df2109c661192e366462e9119219e1c22006c33500190016075800901d20484121823f00a6073412681b10f561ebc002821320fe46546d88cbc8427090c004824d036208fc3d587af000a32bc0298d98800b10840e0832d0646084c002424d9a6603ac00480e9024208fc02981cd192e217412791190ed6465497a824d1979093e11f8053048632bc6cc8031047e014c121812b07021e843fa939d09ce2b246f98ad88487002402991dd01d203ac21a41cd860a05941d5816903de06d4074812080a71984210800923ba068402983ff03b2339446c82af1b2e08fa029c0091a1608fc00491dd01d603a409086610842068416a805306861df40e687b518ba36520e6d1dd05aa08fc3308421034217a43d791751b29014e11f800923ba03ac07481210cc210840d08053039a31748ca90cf12b632f20e6c03100a600248ee80eb04da1fd465a8663047e03a409086610842068469982430bde093c3b887670a4e18ac0e6424f8012477416a8661084206846d14243992e17cc42e84e512b614dc65e40538fea00248ee82d5006208fc3308421034217a40d887ab0f5e171c109862b045a014c59f870501ae0b643b88d4b039b093c12181cc849f19a4336864d06022b7a121c45b00720e8c29041cd91ae21ec0e6423f8cc231c20e6ca631592264455e41b19c1e099a098c1310362050c6da834282d734dc2f182ff04cd050e2f48089036103de2c98ae081a32554565403394c64e84564403180120fdc00cc3af0829002618980d1001200c427f8031001210fc1c1803307fa0c4c06882630032060421182ef0e8a49cc3cf831906121764840818d0d5a47cc37c87650002038674685b51e1100c600c8009062600c406840338012006418980d1004200c6395879e801300c401080f70c56013c18980d105561d1400c86690286232c46688d7060a056c81a903910f6096c0b58033271e27ec337900705c20e043c2814b01b20c648a6938523a6335c070800882d7199c5974143809e0aac33488cb119a40d481c825b0e960a1462d816a81ef00c40278021055613dc00c8669119a40e407b81430f6600cc1f482e90acd05ae0278b3b08922c6a0a1c031009e008412140f7809e008415584f70cd2233481c825a806300c4327866301ee05ac16289f10c5619a4466831301a215d40a18439047e102c58981cd15f108fe2c1864f0cd2235c43d88cd105206ec7a58ca909c2) (ReplayFast.packedGroup 6 0x33c0078005037a02666d68ab080af033c3158057000a0264327810c813318ac205864f07ca19a404c88cd20720e642cf8c2080af033c0078005020a015c002800f019e22143258669119a40e4076410597922eac0f08bc681db4a7c4fd88831755033e023800f000a033c0768b8b17b6193c1f78105051a050c09840ed800a011c0768143019e003c0cf40ed81da1a6c14640ed819e011c00288cd2072048c07681438cba06fc2f18d2717d2486c23b915109ea0582076c00501d9048e1468105800a033c35440ed8c5623949dd40cf819e003c0028a6f1b5a2a1a067c0cf0c9e228420583e511ae21ec37940cf808e003c0028a7314fa03b4071813f14f102de1c2933e814f0c5c8a991b880eb003c53b40638c9e102c35a4047801e0014023887114c218b455687f720dd011e023806300ea026e205933280eb102c1f3862d0312001449882250c9e1a92031c047001e00145398595268d011e00280471b5a2972023c00f14ad00ce3d48b908057104406f854f122d008e205888e801f001400789df1a164774011803b11aa47dc3f1918513c2325c3be821d0fc6185c01581991ce500ae3f18095232a018a011d32f001f1094330800f0056397c0158033084a198400781c1000a011c8ee816702da15a42ea8023089e01d49ad80f1014e091a023cd0b000a0a340238403005647749a281630a9200cc212866103822354101918518f224643a08753234a321c27489e5222e026a023c005080600ac01991dd268a342c21281c10406461463c87590ea60ecc7ec402b99ca011c3308c7123ba03ac00780e9043200cc002828d0056058a023cce50cc231c48ee80eb001e03a410c8005006602dc015c04701d609b40748219036a033c97a8473049600ac09183b2819f34cc3308c710ee21dac0db824b00561d1c091830f07b21d243da40479a1609d464b804722a616aa05bc663019e157c78b8033819e003c8ee8033097e4bbc00780cf0bde00cc01d80b70a420c043459361268d02de00780330076178c05b828c8067003c2f18661084a06848ee800d019e070411f80e900664bbc32188d904ea40b40258c9709f2094462e86f91b2900ce007823f0f4217bc06780050c5600cc2908f870bb900ce315800f0bc60a34325866511ae21ec4668829119622cc067862b000a003c11f87a10bc60a3432585ef0c2e342c0a585bf02d6121c1668032819f033c30b815f0cc21094831800f038204140a1856b0fc62782082c0cf0c2e003c32084250cc207040cd810519d6344c311858b0ad6162467d89e10eca34e2082d32f019f003c330842502f6041406791dc82f74bbc3f48d12820b0a340078005080604140bd818f03b600ea0c7c5490c821094330818f047d05ee2f7816383b61772082c617000a003c201817b020a058c21281c102ca057c10191dc82c71094330918518f21d6439e874d02c6185a082c17b000a100c212866123ba06848fb9155020a461463c89190eb21d343a986a31db505ee002828d0c96003c8ee80e901d608fc10c866d02f6232a0c7c18f03de03a40758219039645449f0852313e9058e32081c102ca058c0af81430f46350c2284105820a185a101d2a926b631fa082c425038204146a641cb8c8216a42d5856d08ee0d7a0c7c1c102ca058c0828c9707be454c13482191012092a0bdc8b30c2e1e84320814b02ca092c2dd8c9708ee15848a985ac82d72b3455985131581050e320862309ea1362067c0cf0bc615a432f81670baa19041be807501e211b42ac8cc4819f178c2b4865f02ce1754210910106fa01d407480ce816f18ac05b410f8bde080a067c219253902de32586aa80bf2f849a48c02801f033c0078ce5051a043c02f8d0b016e05aa067c05f000a2ad205bc0b7186a11245ef405f801e043c6858ce502f60a3430b814b23ba0364164864b0076189c0c780cf0396050c548805f1581072e55f936126b105ee30b814b19ca0a3411f87a117d642344679060821f185c0af84250cc2418c67281c10c8a1fa467584e300f2188c74d92bd0336065c8c28c790eb21d4c274852e819b00145438ab308922ac2007c005019a072c0bd80cd0312084c8ee80d90b6200ec0ef862b152629a44ac8aa5073210243ea82e504c23e2c7668873016a02c4087884d057e0aec3988c7904a61e8456183710446003a109c17b00760334146864b14d22a941cc871a82f70014066817b03972ad456789df0357076c146417b819a05ec002862b156a10e48928073158505ee066828d000a076c55a40cd82f603340e581ab039b4c9c41488cd0399072e0e580cc839b155c29d41cb87ce072c993882b1052216c43a8399085a0f0c3c441cb800a23bc55940cd94ce1934066417b83960a340bd90608397072c109803a8397072c00281cd04270a340f0c95120c107369978b6c83970a3432581cb07ce1a920e5c28d20c2233481c9245051a192c0028b5507ca1a920d5c00513be2ab20c7c64b1596050c566416b816e30ca0a1c54d09de1994465909b1166150c69f8bea816f0e2405b40c587124a22046c2f90119017e172935880a70be41c487ce806b0be43e7403198ba368a002c03100be050c18980050076014c3158035018a430446b887b0faa047453b41438626001401d80530c5600d432580c52182233481c81430f0a05ac5c584091fbe)))) (q (q (q (ReplayFast.packedGroup 6 0xec0154021800a2aa45778793004100ee0028a8313d60fec0028aa915de1f8c575920301be0524563402b800a2b4a010c005152e2b1c1f5812a801f21d436b400985de098c20d90dd02c608ac0778231053d0016039800f000a0ff421f80090dea00ea004c00f000a00ac00483830c9610fc1fe802108461d14692879f0e86098c177816300821cac3919273193e0c248528ccd030e036435686f90eca18ac0008669119640d407091cf18ce1482010c073026e0084204800f000a03f41c14021801e001431583832182232c81a802b0131003e015800f00e6018c01d8021051a10e4163805515662aac32680c88043015431590c1119a40e44fd878505121c544678823119622cc32583e90d4a16c40598021001e01cc031803b0cc231c43d08663148a2ad454383a5011a042452e40b38042003c039806300761d143308c71084a00ac331826305de42043a4861706e611a4867817d0bee05c2010c00f00e60084522400f80aa01cc031803b0cc231c43a28425001e10fc13182ef2102327c37a862b24e603641e683e101661cac0078383007618ac86088cd207227ec3c280cb224902ce00783832182235c43d93d11556003c01d836f02ca0da41c190c1119a40e44fd8787051220a4465909b0c9624c45598a5d156206e414981d111d613bc1d188b70a1602cc43681011d3d0326203891c80c701cc53980550192018c039811d051a10e40718a44823b102c03983bd1489018e039800f01921d141778c9f01b201540318a7281cf10041059074819301cc09b805514e618ac0da900680ab01cc0158aac80830ff41d5804100aa0c140738169041d026619b8a76811b19140df8189024e167431185610ada16ec0a5835f0396032466785fa80e70234168862b03b61b1496687a11216227c334864d00e608fc146811d0132102423183dd181104760158acc80e718ac966890b113e19a4326878f0a5600ac5df809900e610240f68ba0811b023421f81aa81f3098c21187451009032e0748747043208dc0658328811b18ac00781db0f1e0a34046809900e610245218439148d0236007802b1491013e06f8a668057492c01583fb0fc64a8c0c7802b0fc6047407c804f026e291404690fd01c729cc1868aaa811b2914146814514e5013e0c7802b0fc6047407c8419035643f432e87db0f421b140799201194628fc5218a41148e0fbc9668411011900ae08e87e30056064c699803b230a1e8402786c51479013e699803b230a1e840ed828d009e1b1401d404f807607340278a4f14a216bc0718a4a83272514007402b83261f8c925800f05e24afc01591d10129064e0c981370fc603cc71d8a73036b037c559419f876e02520c9c7e301e6063c71d9201069a064c98b8a56832726dc53380df14b5063e925800e827706ec09d416b875a2c320b1c2ef210104a654e812914ed05868b1920f03ad04c6009847c82570be41308207070a2152043c3f5029e06e42b1811521864ef44139035116617f404381e4824704ac8c2411b8f2639e2087c4ef0bfa225c286410d82ce06b2067c7d10bad03360e28874813322348b340558756015203fc6410f4501f6328922280eb102c214406d8c62160202bc6551f2d00ae17882de804718c411a402183120082007c005005601d4011800f13d6015c537864f00da2a1c837890b0ffa227c30a892880af00ac547807f0c9e01f4036862d00ea19040158a8d0eee11b42f785490cd62334414903900ad01fe03e806d00ea003c0158b8d0ab21dda03ec06d0c5a01d4320800f005601f414685690bc601fc32781ce80fb01b440c88cd207218b40159083013101b6015802300ea27ac52c402b804601d403e802b0bde0014066828d0ad210643f185510a66197446d81c306561c0c10a806c819b076c066407d87e618ac03a802b0bde008c4f5810f0ab2141439387211216227c3f18229086d015e15986ba805701d40118005021a00ac55788fb0f1e076c56a8d1f051a042c2f1856923720c5c3cd86a70fc608a2015c0cf021a01d40118189000a1f8c47d864f07e218b402b8669021623344149039277241bc9dd87cd015e2ac4559807d0f0a1c54015840f260204dc555847504d62072086c62b019e0014011807513d6193c08688cd2072420c52e410d8d1619aa067c0cf040e003c011807513d6043400285ef042a295c3f1811b01aa37bc70b411b8ab20c0a086c00f019e29e40718a7c819f003c06741058bc606d2076c39d0f85033e0028a7280eb008c002879d224a01d2062c207073a3da205bc0b71eae09e470640b79efa19d47df40758fc63cfa02bc64f03aa19a2023c11b0189008e0118a8b019e008c02b800f008d015e02b864f0046033c0028c110c564b344858521248d015e0118074808f148443890f480670fac10380b68047015c0198047020a008c0764105808e0262076c7a9152102660028a868067011c067800f000a2e3c5c392cd1216227c019407f800a2e1c0718b90808f001402b80470c9e01fc12b936710e901fe4df8ab2808f015c023800f000a29cc3148399118a1e3c538807f087229d2032c31d0786115a02bc0cf001e001404c8a7a808f033c023800f00ae04bc0768105233e02bc086864f00c904369c3929f121222745ee8bcc820b03b4314819280cb4a7c032890a81db033c0078005076a) (ReplayFast.packedGroup 6 0x3b9c77591590f8e122c37384870bf61e2c113847308ce3b920dac6391f0d060e8028183036a374a0ebc00b0b1a48820eac5311ebd074e07c80b901cd074613782cc839f1a344e28051207507362468682839700ac17380fc838b42f42cb87de83870ff48d190030f0a20ba0d5c72d035506f60de8d731c9208ec72041bd837a35bc11e8d6c837b095412441b5894e37820d5c46f22b9060e2598182833f132415b403d850e00f20cdc3fd0ac9064e1a28305077100f61dc803d077504461e58d448073044401c8911124106467498d8d031639b2088c039022212bc2508dd48223372c2548fee81e315a432b8425022241948318c0b01e1063e2ed8874830f0ac40ee417b860e36c40fa41758fca43f209bc1e3026d05c63c7811d87d24e3c2aa811d10e902261ff9207011247741538616827b194c09e41698ce636ca0b2cdb31f7212ac7de4163930e067a0aac6cd0925052608a81d2828b102c67941438a1638a209fcd23077e23ca09bc14d056904be31d87e7101d04b62f8881682570bc407e412781aa02e4715412192be43848b2411f8736017a08dc9ad1af206447304021823603841fd81d900320b2407680ff081e06ec02f92bf0041046e02f80ff059203b441080ef0c8610643f1811a823b17fc934411b99da018e3c7838707de0be418f806310ae0a3442f865d25ca357a087c3a3005504261378313040e0eec96c41058f423fca002c0050a05040600288c081ff001456340fd800a2aa207cc00515c903be0028aee81db001454140e9800a2a5a073c00514d9038e0028aea81c3001452a40d381d205d2048c6590d0e024434240cfa31a1b92066c7e121f9032e31f904b004902962f2865708c9028632d906518160a5a04cc3cb1085022631f8c1880ab2664000403b881618e41f391110aaa03344394025804a0154004828d0076349c9778be90286048202ac01900120a340df865d0076349c9778be9027e11cc2c780a501a500ee002801900aa0e04004828d19ca30a4044800515722b4c4a98a97150600ec5778ac7197206ec483890d146a0be442d827081130014614879d00120a3400c843900b20bd476f405580120a3432e80990112015432185690bc60282044c009051a06fc2f48089023e20fc02a8d2725de2fa4052858e80ab001402a879d18523bca04cc009051a0264097810481330014004828d00321e746148099181e3bca04cc00518521e7421c80988193001456e40b38a3e47b2051c8010146404c2578ff8814712cc9d240a18472050c45a409f800a21644238ab904022a5a04cc05526560bd47da4059800a2b4c54b82e5155101560028ab907322b4a025c65d019d006692580188077001402a8ab880330064012c009051a179c00f401980320dbc2008009051a06fc188865d08720bbc3a28c71165a327a00cc0050802076455c8aa915a62bbc204803a80130024025802507fe0062025c00500b2002496d8025013218cc1ff81d925821714210904b0c1e40f48a2804b1b5245dc0ff814b261604b42d88c7104da1e848168c9710ba0abc1a281a1040a139c9ce8c39189a1c4c625405980124b6c04c863300b10266004802506de03e4960405980b20232032c5f101fd018e17c8389256a4112004c0251c020022013c653037612e2004c005157200943e980050012303c0138005004a1fa45638a830f4e194c0ab84ca804f00140158009181e00141f7802515ca01cc563878f0c6a190c17c84070f4e1f2c458890105c242d433c84230e8a0d5a004c78f001200ac00280250fd22a0c20583990df62a5c1748457146a21dc57787f9027e03b456e4009800a00ac1f78ae50f1e18d43e58907121a216c43d8009152e0e641038064801300943a281bf0802098c1b7802705de002407c830b24e6039c009926705390096012806301324b6c54c409980c64adc03192db004a2ab404c92ad1561026603192db004a0fa404c8a870c6a1b8494f80af120e3d0c97788af0216449482e8ab48133018c96d80250c7e100481790b508662ac48928ab5021618d43e5806da23601b2039c00515a601cc577406380c6477430b80990b8a4b041a784be813300140128ab880c70094031805f011b00144f88aee80c7016403180250aea06fc02f83ff025a0c146cd83ab1a021a9c05192c080c70094031805880e700141bd8ac680c715d420f805f080204b418283ab22924d941bb93711a1a3de202fc005157101660028a8313b22b1a012c025008200145548059004a342c30b814b000a109c1898c0f08122b1c17c87a706b237cc4318aef10ee42d43778a9680b3001401283131a16185c1648661084a30bc0a58c0f081a0be43d3835910c2217c479800520724a6c8418c450c0a18d485a817b00bd01569228aee8083185c8ee801f005e066c0508f42804b009418987e1003e17b43ce8974804b00145418005004a2e9c02081bb07de2aa44b1878f07322bac06f90b525de2a5c057826105ca1bbc02c87c910e621d43018719206a2134433884710b2027c0f5915b05fa0bec13e81550e660822020c005174e2aa4577803b87320b9c51a4025804a4adc01d402594ee00ec0208a8b00aa00945674055837618fc31892ad23622b2c2a4855d159a1c740878ac8808300ec31f8401205e42d4219810b0ca606ec5678acb0ac618c44ab811a8077)) (q (ReplayFast.packedGroup 6 0x298c2a986c1059901d603a806701ea298c3808113155d01d603a8a4a8227044c03a8a4b01ea298c03388ab15b1044e089825d0fca0322089c0c90fca2af453c8075243e1244146406781921f94033811b019204cc0898ba921da106432c863b027e1a1208dc13d01920514700811b104e40d432a90f9157a43dc089825d17ed05160898827206a306c6248c5b04ba2af209ec0c9243e04ce09980c921da1064089813d183a04fe3ae8986827b03d47a48a62826703247f987a100ce046c41587f900ea1a1c2fc81750b962af41ca8e97253605345e14067904e03240fb80f50d6204cc360806682673fcc3d090ed0fca01d404889ed0a921cc406c81f702960a343058ad68237032403a80050d6201d45828827206a032403a8e01166a43dc58e41139062243407a906f14c501d603a87e30d122a3203ac11304de03243f180f514c60c8403a82cd15b2156c962407582260e7410387e3019201d4189826f01ea4d4c1d68ff3255a325c06a82171be101d613780f50cae179c45380748227032496b8aae81eb02f456492b7019102f606492ad017903967d8828c817b109c06480f514c6032c00280bd14f2039454f8409074a0fa42bb8ad681eb0394213937d01ca2a7c56a85b3151a10249998aaf0c6e03243f083e7084e0b0c65990172006468c0578ad910ea142c3c285db10520a3484e80f502160e8c53c81c302f6274c86883b91fa503d62178873037207ec31c934710ea20a481a8fb1027a0512073c18f2221039670080c881bb4ab40024041808202f2069c153071a4f4a062cfb71c8e02dc0ac8fbe814f250c53d407f935a037408d40798c321a0a03ac0d503a23812039c3950f1a04fc3df4067859a1dd2031c4ef00ad012623f93d708f900ce07a86d101ca163c279847e806313bc4358a128043008400bc07301fe019c024801701da106432e803101fa038c079932101be3282018c04900c60fdc01982a90061018e073801700660124033807301da03fc02f806301c201d417c83ed081e06e420c865d0fb61e843d787ab2652154c05783f90aa20bcc11880fd0546097c3c8406382261064031407581d203fc02f878101de15a42f184190cba1f6c02f878f0c721e04077838924fe23ec08580a701f101ce033803321f9019e14680490066005c076807500be0fdc03380ff18b61e9c0ab883710c60e4c0394075851a0124019801701da039c64480ff262e41bc0708901206a0eb407190f702f901ce21d803080cf0124019825c809300cc00b80ed01ce00ac0878049051a0f9c2058ef7017e07f407080ff07564ccc02f4049806643f407f80e700560f9c00b80ed0816043c999936b01c6195435e803a8067005c07680e70fc600ac087840b07ce012401987e3002e03b4073806701de03b4015840b00e3043c9b5406780be043c015840b07ce10b443a882900e20a3403380f913b603a41fe829a80e315d420583e7085a21cc81a8653276600ea033d09d0216069a024c0fd0aee038a019c0e70fc6005c076809b005500c607e812b2449005e018806701ce03f400b802b081200cc074803107ce043c891810f00564ccc3b4909d00be1e14085817a806700c420e8033002e043c01580e704de012497b8eeb0bee17ec03880fd00b2102476a89d51b82115407c40718062019e06991dc8093342c018c0170066039c01880e1005603fc203810f0c723f3c83586d71f16017c43a807505c209e444480e88063477430b814b01fe00cc0738017006209d407e81cb01ce036400b802b07ce0e2a018cce5051a01cc21286610056043c009806718f240b464b8049192203a4099863901fe339414687a70c2e057c03891dd080e0f9c0da805f00620b846e0853711624a143c2871d245601fc07c4031884a198465e83d9079e0b2c971803106c5012607f8ce5051a1e9c212802b0382012413182ef0e9233340da805e8093477406c8617029603fc01580fd051621cc0244067884a19843a28c908067005c01983b9076603fc087802b01ce01244398ce5051a1e9c8ee80d90c2e06640a584250cc2445c0d081c11166305c07e827501c601e4328807d20b603240778473036e16ac62e833100cd012601580ff080e0f9c215845705c2072c19980e88067342c30b836b083a198430b91dd038a034c48c843d1c86269200bc4170066005c22080e8802f00cc00b87e300be1e3c137805f073a0d540624033802e017c073863921061e3c483885b0066492c0744033809200cc07f4049875a0b5c0704017882e039c0d68661265e222c3f180fd0e7a46143d0804901fe23541c9822107ea3e6c1d78d2301de3aac07080ff04423e4417180e903a6005c14681530d8e3a7437e8d9d02dd074e39482110f2e3fd2024c3f7060a0ea43698048835b105c0e0932f22d60db419240678f2a019a0bec12b012901963f3806482a3179c0d64075805603fc070838d07d20544076807510e640d487c865501c5054601580ff080e03841c683e90c2e47740a580d9085621d441490390b3e03bc4f880e720d6154c84e87690e2a042c3c28151071603f20a8c0af13e2054407481d3034e05f2038c61700e24772055c0ab07bd03ae87b81132475034e99780eb25ee09b407180e71a16185c06986170296038431c802b07ce06e414683490552043c11f93d30f420dcc1b580ef1d8a) (ReplayFast.packedGroup 6 0x4b6c00c40dd8be20372064cffd03b63792061c7e5245102ae31d85eb0b3616242cc938a814b00c47ac40a181560322034d2b7002d010600b802580820b2403485c5004901a6020864500d210cc10692070186161a034c0410cb60f2c0f9906300d2138c03e934480d301042ad83ff00823a6c1e5865b03e2040c05081f3079e01a432282c909ba057497b80a5076201cc0e840418082005a050d0d90b2202820aec5270a4a1d7c67580390ece0632034c06900d605744648f4280d3196c29a81f100d20f2c82341db8236403a062c0c51c35076609b8d8c836b1ffc2d08695036a006c864419383260eea0eacd830266362a0e8cd811dd204dc7724183826e3bfa087c18303a2043c08f8dce83a3375c09b8ff08307377c0c18efa839b406409b8de6839704cc0338ddc82bf18d4010856302bd07166c98f0702363c520e1cde3036f3fec033901e815702ac31141b58d2e11d427c413f827e1f6a0d6c3e707ca29620b7c16f1b0d069e7838f1f21c627dc79981091b250686041853e833b020c02f419983760f220c7c6372421060e08d900882fb03b4002417b81063c520bbc55d002d05ce261875505b500060008eeb0f763c820b8c009051905be78c80671df505ae119873d12d505a632b921a82c3004424041499e3e3c1c099810f02d23cca093c0f10bb6296208cc63b0bda04f2036c11500d9040641a9035111221cc2384065a43e2b82018c01705e60bc4018806515462a1487687570ea21d740768127154103b6956801680cb005c08c80ed0062005c3f382f305e20b8420c90ed1fe61d7495691af228218ec4f7814913da019406f816101264b2c080879d224a396a0b0c0390fea35c48e281bc829347dc696847d0071049e09c871d02024062076c031002e0bcc95b90ed0eae1d4408092ad14ce2a4456f857d024d019600b8a7b14de18d438e813909de0fcc130806514ae482c057828080cb1c7431a816b10960582018c0170cb205bc00b87e700c201942ae82f305e21a1464086250c7e0a340768aa514b62a8c5508a850ac606e4328878d006103de53f8a7b14ae052453740ed851a005c342863f000a03dc076841713da07dc64891f72206323c12e912501821e7473740ed81aa29fc53d8a7d14ae4e24053865101da37ea07bc0170ca63fa40a78835106e20a484680f7020a416a0b7c0170fce15744874087954a296c5388a43154618c4329808682331d5c876409d8c7e0024929828c804f0e0444440078ca618e420581bb07d248b403680270ac62404485811902be40d40fd87fd18b207a42a9809d000e140473d416b87e24b22036c06d245d05a697f8f1482cb0fd41f98a5882af055c694868e82c302e438e851082bf137c2cf41599172494a09fc9470fb904ee0ac8f2080ab04ec00b819d035204fc15b81550d0e0a342ad80550cb204f431d89f702b23c8488c875512d6325a0accf0b02263bf20aac7e1002d04fe09d8017033a06a409f813c828b494c09fc61111724864357413d8cb24b9a09dc0170352205a03cc61300f100ce32b803324b1019e25880668103020403341398a96019a09bc4af00cd04ce2568066825712ac033411f8952019a08dc4a500cd044e2518066821f128403341098966019a080c6ff00cd03fe0dc828281fb0e640b840a18272028207cc655027502f660f80bc81eb47b40aa40ef831220b2076c62f05b900de3f08976806718ec32b80370ad240ec37b85a72192004401940e980ce05a4871816481c71514304854081c345ec2b4817680ab015474740c98e22188a063c6570399028e40f8a5c813f028c2758066811b43448f385152435020e243806680fb380400b40758ab6005a039c0c702e501c6041806680b313a40c180668073139401c806680574e74033402188c2019a00bc071002e00844f880ef00b2043c01583e90b3e37cc48687a110f608fc07e81cb120501c602c810f0056008400b80ed081627c49b580ee80b3016420980210752005c1ff913880b3008400b80590119017e2df86070b79016602c802b01fe101c03840598fc6008400b805901c20ebc586405980b21e8407f8017059203b42078021029a01cc04640598832005c16480ff00421f6c307865d20960a3408081810435008e17c840b072e0f8c09b402180be008400b802b004a0384011833901dd008e01180590522005a02cc021002e00ac02f80ed205e361431a80f88047008c010802b00be005c01280e1072e0f8c02c80ed13962774146887310be19740108017004a038402f8c7108721e846af80fe80b303a4010802b05d21984011842301d20084015805f002e0094070839707c6081c3a28c7107761e843c78d23021203bc29b864301c605840f88f651d6612740ea402381d20084015805f002e0094070839700b2081c17a83bb0d6d00863f1924b00be01d400b80210f1e038416480ed0a660a340a783fb082603a410380c9004604ac07e84430e8a0dac39d87ed1d31008e010801700ea038416480ed0a660a340a780e901921e8402f82070f1e0fbc071811f04c207ac1718835106e027c42388ad20724234057827f0046284c03e871501de03e467a80668193038c00b82c901da1f6426b873101fa10440f580df05c61dea05ed08b004901d600b816b0041019e03380bd1591019e06480750d62032403a806701ea))) (q (q (ReplayFast.packedGroup 6 0x1c40498dd6800f005c003828d00122a2c0078a41019629640d6803b152648bc99d890d150e21ec1bc8991151100ee0048a8b002e003c52080cb035a2964003828d002e05b454485db0d39003e01680091516001c14683a5007615a400b85df07d2003c537938f10e640d45488cfd0caa2a242aa82530296012a007c01701e20f740938a59001e2a2201dc3e9074a2a4c917890d10f6397419c89dd15122a1c0bc8a6e805b001c1468017005a487c549402d80122a2c1f48007051a005c917890d10f600b452080cb14b243f4544838f22223394537402d874a348c3d0801721fa47ec54484050a0d0026003828d00122a4c0168a6f002e00ec0ba8a88807718c400b92b714b205943f58a4125ae011c543402d802e0b2497b89df02ca2a245208395020a348a004c017000e4aac1464007800e2a2c0168a9300122a1c00b92b725ae2964520816500d900ce0188446805b001c5458009150e0fdc2d880170cb210643f290ed005a07044f682cf027d00b60038a8b002e002454392d7148218ec1fb8a6f029e009e7f987e50f32030c1978e96800f005c2138027005a29bc3298fb11482032c52c8007074600ea016c0170cb20fa40138a870b62022452c802d148201b454987e100c22a4428e817a805b005c9208a8906f60464549402787c600245458399002e009c0658a41017e00945374027802e19640048a8b14b2009c8378a89120207f442f8a6f251610946ae4009802e00b4520800914b241bc48388af133a04bc549402d873e1e3c00b92b71fe60e8452c402794b2009c98b8a40804f005c920809b14dd008e20f80170cb205940118a8702b62a2c1d28cf7014e07c43f08e811c39008e98b8a58803f01f40bb80170fc2156c32c80270c7e4adc04e8005005a007c5668aa300460334072402395be00140ef8ac1029a00cc0118ab313e23eb457380211d1100ce0df81810b96170c3eb87db23d23cea016c017005a102c051802d002e19642ad87e102ee152441c8837206a1fec846887300662a84277804f051a03344ff8a9a809f19540a7808300be447c29e4033a06a21cc41b908d005a062400b855b02ee00cc02780570519013e06689ff157d00ce0168189002e009c95b86590fc21524031873112d601cc81a8873271d00b60c48655002e009c95b863f0cb2156c3f081770a920cdc54e8acb106a20e441b841101be13bc03188990ff6208c398853f0fba25ac1e58abb029a01cc1c88635032a042c08d84ce804f005c2ad87e102ee15240168027000a00cc0278337153a2b2c5308835107220a43fd80b111560a3490f8ace809f00cc00b855b004e001432c87e10a92021c5328a5b009e074405690f70e621e8441b896b10c6297c0a681870695021e2058033002e156c0138005010e028e3978cfd21ee0a340668a9a810f00cc0168027002e156c0028177106e40d4846887300ae0a3406680732221015e3f081df0b62053c041851d1d16017c33f8180806700b401380170ab600143f08acd14ce102c1f38033106a20a48618ae7243e0392019c7e10e5e0a34066921f15821fac5734027805a077c00b80f30cb2156c3f081770a92009c39887d712d6015c0198087066e2b3441c80df0ff602c414685e71c6d021e01980170cb21f8401387310fae25ac3ee83cb0ab600b41ea8057014606ec0bb85490c6a021c5608a5f0caa13bc87b8835107220a481c88690ff6334c28b85610162042c057828d054a179c86891df0361021e1f480170cb21f843ee8405016a0a34349808714cd02d61f4894918b502c632980df09de0682019c0170cb21f8401387310fae25ac3ee855b005a101402b848f02ee296c54e8a9b07ce02c4669810b12922a8c32a8a9b03be079c9c0814b0bce00cc2838aa481630d7454d40a3805a005c2ad85490162028c52d8aa3150a13bc0c740b1866e462406840a3835a028c5338a5914be0e3c1b240a386b6087c3498a8880af1e845658aa114ca063455f83e70d7d009e01681df002e03cc32c855b0fc205dc02b816b019a25ac454851d051a1e840138adf031a0572013c6530eba15242ad81d1031205dc31b80a30162018c2778083153a14f47c3815f114600ec0138a98816305dc5668f8702be2acc573813503a5028e2a4855b03a2076c6b540578a92005c2ad81d1005a005c2ad80570c6e06240518a9d15462a6c2058d850a0e0e3c08140a3802e15242ad80570822018c5668ac107ea021c146865302ad021e283838f01ce2b9a02bcadf15962a8455f90f707ce2522016c0170fc243b401887550e9e00b405283ad045e01544d2402d805a005c7f987a121da1cc42ad81df0a92001402b828d010e10447a880a280af152400b855b21da1cc4002802d083200c43f080cd130e015a051cae100c62b9a02bc1d100ae0f5c0318aa515321e0454d402d802e106401887e1130e152400b855b21da1cc40e8802d031a028c2778063031e492c54240a395662a8c20880ff24962a42016d24b0059015e56f8ab101d62a82016c549002e156c876873103a218ec39e87411fe619646b580a307da076c56f8aa112962a3c87b80570822098431c84b5016202d441c84ed09e2066401687fb024a094417e82fb01c60a34359848883b7249c05c8063152107465328a5b00c6299a0c6cadf01be2a820aec0831ca5040e32a803a8033) (ReplayFast.packedGroup 6 0x244058808d000a434404583bb0772064c4f8819b07a20354038862300de00a46bd8d6904f6008a046c091016233c428d408b815a001405588488103013c09f404388de0722014c0290086363408f8f1a805300a4787405d8136033200ac07500be02c401280ad08f611f434c869700260054761405b80ea009405680b302c9010e79180631e6d00a6014845f0086070c02d80631bda019c031902880b7010c01481cb0399010e014804303b23c6a021c76b0085014e02b80532319010e014804325fe032c376834722fe01d43aa876f001205cc01081a31549010e8bf86ed005237b409b8f9f04761c143648eb2805302340b0917f1e0202fc7d481f900b60904040808b048a3f148f3802900ba4f340718e831c5612549028f1123ae48fc36c8ea51cb2010c79a835301f6025c0ae40bf9e02048c67492ff2196004485581250a2a02fa091cce91e02012619d80b502fe012400980112192289434a847b0b1e048a0b0c08d1b9a12f46f3408d811a37346f18161015e479c37e917f011505860b08599031237aa046c10902f20234791818d067633a40b581610b3639f40c58e191d410636046810919d217240c6816b1e3506368f2819082ff06d43f7408d8dfa05fc046849b0fe50236084817f202a33a405a808d04aa3df20bfc10919d205fc0b5818d015e479c12a8eb2831b33a40bf816b02c2166480d818993de38b20b0c49702c212520c3c025015a034424b81618d2a05820bfc005015a00942c2416b80be02c428a816b0c4617040bdc497092a00749bd417982121bf40db8ff700c640020bac4d513ed01be0378c4682db0e941ca8c2c82d7026c058912082cb11ec23e86990d2e00542b981648237018c08d4169816a026c86a41658162017c009801109f23dea0afcd891e42019c77e412b9bca40840338ffc8237046c8088ff100ce375a08dc11b022604ac6e7411b9bd2046c7ff40eb810a024605680a301d6024209cc56d0bf101be009870a80b3438c23d89f708fa1a54175805880d70e94567405582720022021cfa91cb20ae48134001804a010c00081508087009405a806b00de19ec308815500c90006012805502be010c0d781650ba21b7c0004165804a3c2a0afc177011d05763878841044d056e009801b011d05665d58a7f177a2ed48288b4a824f15a40934157804a05460aa8084802f49ec00b403b8076005a08cc119002d029605280168033006400b414d82a2005a055c0ab002d037606e8016813b027400b4145828a005a096c12d002d052e0ac8016827b05ac00b412f827a005a093d1df002d04960b4801680f301e400b40c7818e005a01bc037002d01260248016817702ec00b4123839e005a08ec1d7002d042e6408016820b06ac00b40918122005a081c707002d04066d0801681ff25dc00b40fd8a3a005a017c02f002d0186030801681e3387400b40eb8dd6005a073cff3002d03966b5801681c740ec00b40df862a005a06cc1f7002d034e454801681a305fc00b40cda362005a065d21f002d030e7a18016817f45bc00b40b9a1da005a05ac657002d02c63388016815f177c00b40ad8bda005a051c5eb002d02862f28016813718ec00b40958be2005a044c65b002d021e3f28016810b1a1c00b406d8d0a005a032c683002d018e33e801680bf19dc00b40578c7e005a029c63d002d013e32c801680971bb48bf834705b500ae273802a808f47ec00b403587ee0d12013c41902c500962f38016801f071c00b90ed249635ac05c80068013002453d80251562003c565806914ca005c96b800507ea0fdc0ad8abf0fd60534570863b004d003e0078a65084e0094558800914f6005c7008aa115be021487b82e102024e4a007c0251562005c96d8005074a0ffc31f81bf001229ec2058659001e2afc182841f1f624dac1468ae10ad20282012c0251596002453d8017006a29940658005008e2b840078abf1f6203f41e0828c808f00945658399001217d453d4035801229ec012809b15950096012800500d24c5c5324025802e00940978ae0804b005c01292b714c9009600b8025157e0fbc9178907115e26740ba828c804b005c17c8389256e4a1c532400f801e0a340b88fb10009003e20384270692005c065807326d60014570814d023a03f43c284d31561002600b8e0115421f842129185004a1e8453281b9006a2afc0048acb00621b040fb8095130e2a3c0a583810a5a2ac2004c0171c022a8401a8abf081a009453287e1001e0014004828d1f120192004c017004a29941f38035157e1f8400780050012034c5704035802e009453287e1001e00148c28e011542033401d828d159600242048f8915c1002600b802514ca1f848c28035157e002401dc031123607da01ac0170fc246143d08e011542054c01a88bd10ca0af2004c009159500d600b865900c2067456f400987ea16c400b86591f6201b453d8ae100c22b7c09180830011003e0078acb002e10949769241157e0a344e9837b15c1003e00b800f151e1094976817114ca490455f828d07f21f9496b80c313a62ac41c0803515c1003e00b842525da05c45329241157e0a340078acb0fca4b5c4e98ab100a62b82007c01724822afc203842704de185c0a5842520ca0364976828d0cb6380470e87e102324e4c55087a115be1f7457082610ca21cc42f040098312)) (q (ReplayFast.packedGroup 6 0x4c03e8b67081200042628004802700040028f6f00120174573400f96e6000c000800500160554004800d0bf2310487e816d022a1e349168453120e22bc1b381331fba40749218e7e801b055400480ea80170554042800982ee000403a800500e2002402081770002024c00587711b25002e007800902ee070403a8049001a002c000809302bd003e004800d001601d40bb800f002a11f4009802e802b026c097400f82ee04ea006c0090eaa1dac06b400b80124774006805f001202240e0800f0c4600040bb8015001600240448075000a024c01185f9020e4bdc40883b923ee050403f40158ade15ac2fc400f80124774054802e801b002403a8177010e0dfc007800d015223e4386870b0d2e1a7c3828772801f105c043898701120704000806500f2026c08e80c1012635da006c00901b207040bb800100be170c016400b8ae204e2004c07d0016007c004806914ed002600f8a71081201d4004800b000200141d2863507d24dac2168a7f10ea40e4841884e8017007c005800100ea00140aa8a7114ee10241d2936b1e56008c53f400b80ea00240078a56800701f4003800302aa013c000800b0e5204f40398d5480170bd49958ee2800f055402780610006039c8df8069083202e401881770002021408580ed24c202944c380dd051a451c0058c9706d600ec89280c11cc603da001c00302aa013c381813d000e035c078873d05320032003c001000e0e9c0be400782aa013c0018703027a000400b8181002a001c1dc8e86800f055402780030e0604f40008006802f05540bb810a802b05540bb810b02aa013c0018703027a000400a80a5051a01f40018155009e1c0c09e8061000205f40a9814f05da29fc5cc840926d500561dc80078062009a001c0ed000e05dc0aa8015000601ec0044007803200540bb81550ef2001c050828d0062013c030807d000201cc09e801700861e84002800900d6006c1d28a768037158c0a7865320b622f441e93b3153a03e456640198c2e03b40bb81550ef2006400380a100620004002802f0026323c132801b03ea03ba00dc17702aa001c0508003002a0064020804f00c200048818001000a010403e800d06da37dc7748e671dde07d42848116803301f40bb81550ef200c417a4015802a00640bb8010802b05dc008817702aa1de41478003009e01f4000806d01da014c6b18120800705dc0aa8779006201f40008003002a070401e82f4802b001c06e800302ee05543bc800701420a3402780610029006607680d4802b01f40798381006200041dc82f5002e0d843d080151919000e1c0817702aa1de400380a1051a00c4027806100fa00041dd83b905ea0c4c09e801706d20dac137810504221e84002861701e6005400c84d5000638d403b8032803303cc0de801582523ec46f98a7e8023015c066400d8002185c647802e800f05dc0a84001825a003400880150ede1d8403a800121a2234c00340018002004400a92ff0ec21dac0b88075001203247fe9023019e050a003c2a1000d005600080fd0276004400a8075023227da00ac01100ea00ac00a802f023204c200bc15501a500560008011051a007c53e808302aa403a008c00d02a1000605a8025020200040968011037e015c01f80bd0032040c01b90e702d100460008025025a02d400d89f70fde00740aa807d002a004400b801f00de222a008c47d00221b3487189f726560bd407491cb0ee50076012810c800f02dc003401b82aa032a00ac6cd23da434407a811111b61d7402c4001800205540968015004a04aa000c015004a04b40008485027500560ab8015025a00943b5801b0dbe05140638167032e41fc00f80db14fd006e012812d02ae1dac0648025025a055c3b5809d0ede1d543b08075002a45fc26190cd220a012c8c6814b029a06cc9bb8147075e0a8499580c4802b00940938135013615a42d2812d016a005418d80e0802b00940968015024e259c4f1802a802b00940938135013615a42d283c7025a02d424c90c9006a027c00d872500ea454c2e785cc801b003404a80ad004a00540688187092e4bfc0bd80290d3e006c01c80b100be01d4909401582aa007422f8095015a008407681a7012a00543ae848e80430254056805b01da186a00ec00d012a01340318095038a00360128171012a02b40d481a5014a014403180b100ea05d400e801f001a03fc3ee896b14fe0f4c1e58d9726ca21140ac80211e050076028875d0e9e01d404a8067004a02b402f80b100c605c400f800d0e7a01bc150809906120114023815b011e13e400e871e80df01d405380e480cf0094028807502e20254067405182aa009404a80ad01da05d40a4404d82aa043a014c095004a061c97f8028807f02ec0b8402982de00a40ea403999ce336c089806719be067c62a4037809a0144061403598c2356c0338d4080674b4c844803e805b17e4011c023015a028c0498033005a028c05780fc8067013c05780a3013605540668755006e25ac0c2402d823600e2014c16f0212060a011c155012201d405680af004605f42cd80a3012600a40168413082e0edc0c0807e805b028c86880b10b36008c06f8589013600c4931803301aa0f44311806f04ee00b2014c0a321a202bc011859b0b320fdc01a8fa11b620f6c04040238b3616242cc80ad0146024c057809b051a) (ReplayFast.packedGroup 1 0x1c0048001000603b4049800500aa01c46c34007801a003c018800b02aa000400384190bf243f40b1400f81da0024008800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29754 : (runProg 6 (evenMask 217) (s29754,get4 s29754 0) p29754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h60 h62 h64 h72 h80 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R Z7762 u64 64),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4447,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5524 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2298 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u20 Z157 20),Z3633,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1119,(R (R Z4778 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1762,Z6078,Z1762,Z1762⟩,⟨(R Z2483 u80 80),(R (R Z7277 u44 44) u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z421 1),Z3873,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1267 29),Z4925,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1931,Z6378,Z1931,Z1931⟩,⟨(R u120 Z2660 120),(R (R Z7448 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z561,Z4097,Z561,Z561⟩,⟨Z1413,(R Z5165 u103 103),Z1413,Z1413⟩,⟨(R Z2158 u44 44),(R (R Z6782 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3427,(R (R Z7822 u44 44) u64 64),(R u65 Z27 65)⟩,⟨(R u20 Z941 20),Z4593,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),Z5618,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2326 109),(R Z6991 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R (R Z4817 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1819,Z6154,Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z7372,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z488,(R (R Z3984 u8 8) u72 72),Z488,Z488⟩,⟨Z1333,(R Z4971 u103 103),Z1333,Z1333⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u120 Z2763 120),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z601,Z4152,Z601,Z601⟩,⟨(R u20 Z1430 20),(R Z5227 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2180,(R Z6805 u64 64),Z2180,Z2180⟩,⟨Z2999,(R Z7612 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z995 20),(R (R Z4736 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),(R Z5725 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2360 109),Z7089,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z281,Z3735,Z281,Z281⟩,⟨Z1175,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1175,Z1175⟩,⟨Z1849,Z6246,Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z507,(R (R Z4006 u8 8) u72 72),Z507,Z507⟩,⟨Z1356,Z5058,Z1356,Z1356⟩,⟨Z2000,(R Z6542 u44 44),Z2000,Z2000⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4211,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),Z5261,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2217,Z6833,Z2217,Z2217⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7669 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R Z4757 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,(R Z6002 u44 44),Z1723,Z1723⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7173 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z321 u8 8),Z3813,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R (R Z4869 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1865,(R (R Z6318 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u49 Z2586 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z542,(R (R Z4027 u8 8) u72 72),Z542,Z542⟩,⟨Z1390,Z5102,Z1390,Z1390⟩,⟨Z2083,Z6662,Z2083,Z2083⟩,⟨(R u120 Z2878 120),(R Z7515 u44 44),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z741,(R Z4340 u103 103),Z741,Z741⟩,⟨Z1500,Z5455,Z1500,Z1500⟩,⟨Z2270,(R Z6863 u44 44),Z2270,Z2270⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7717 u44 44) u64 64),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R Z7775 u64 64),(R u1 Z8 1)⟩,⟨Z900,Z4488,Z900,Z900⟩,⟨(R u29 Z1555 29),(R Z5559 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),Z6949,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z182,Z3641,Z182,Z182⟩,⟨Z1127,(R (R Z4801 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨(R Z2487 u80 80),(R (R Z7297 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z455,Z3877,Z455,Z455⟩,⟨(R u93 Z1287 93),(R Z4929 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1940,(R Z6398 u64 64),Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,⟨(R u60 Z1417 60),Z5210,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2164,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2164,Z2164⟩,⟨(R u62 Z2952 62),Z7567,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7836 u64 64),(R u65 Z31 65)⟩,⟨Z979,Z4600,Z979,Z979⟩,⟨(R Z1627 u16 16),Z5633,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2331 45),(R (R Z7021 u44 44) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R (R Z4821 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1825,Z6178,Z1825,Z1825⟩,⟨(R u113 Z2516 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z495,(R (R Z3992 u8 8) u72 72),Z495,Z495⟩,⟨Z1341,Z4993,Z1341,Z1341⟩,⟨Z1974,(R Z6466 u44 44),Z1974,Z1974⟩,⟨(R u120 Z2773 120),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z611,(R Z4160 u103 103),Z611,Z611⟩,⟨Z1440,Z5237,Z1440,Z1440⟩,⟨Z2185,Z6812,Z2185,Z2185⟩,⟨(R Z3025 u63 63),Z7618,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R (R Z4740 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1657 u80 80),(R Z5762 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2382,Z7101,Z2382,Z2382⟩⟩,⟨⟨Z291,Z3756,Z291,Z291⟩,⟨Z1184,(R (R Z4849 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1853,Z6262,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z511,(R (R Z4012 u8 8) u72 72),Z511,Z511⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨Z2030,(R Z6566 u64 64),Z2030,Z2030⟩,⟨(R u127 Z2831 127),Z7492,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z688,Z4227,Z688,Z688⟩,⟨(R (R u29 Z1483 29) u61 61),Z5279,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2224,(R Z6841 u44 44),Z2224,Z2224⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7681 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,Z6030,Z1736,Z1736⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7195 u16 16) u44 44) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z340,Z3821,Z340,Z340⟩,⟨(R u20 Z1212 20),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1869,(R (R Z6330 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,⟨Z1395,Z5108,Z1395,Z1395⟩,⟨(R u109 Z2110 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2882 120),(R Z7521 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4370,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5464,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2277,(R Z6873 u64 64),Z2277,Z2277⟩,⟨Z3317,(R Z7731 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R Z7786 u64 64),(R u65 Z19 65)⟩,⟨Z927,Z4535,Z927,Z927⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z6954,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3649,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1134,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1134,Z1134⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R u49 Z2498 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z466,Z3938,Z466,Z466⟩,⟨Z1304,Z4954,Z1304,Z1304⟩,⟨Z1948,Z6414,Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,Z4136,Z579,Z579⟩,⟨(R u20 Z1421 20),(R Z5214 u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2171,(R (R Z6791 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u60 Z2962 60),(R Z7577 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R Z4624 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5672 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z255,Z3715,Z255,Z255⟩,⟨Z1155,(R (R Z4829 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1834,Z6194,Z1834,Z1834⟩,⟨(R u113 Z2521 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z499,(R (R Z3997 u8 8) u72 72),Z499,Z499⟩,⟨Z1346,(R Z5004 u103 103),Z1346,Z1346⟩,⟨Z1983,Z6486,Z1983,Z1983⟩,⟨Z2787,(R (R Z7477 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z615,Z4168,Z615,Z615⟩,⟨(R Z1460 u84 84),Z5241,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2189,Z6818,Z2189,Z2189⟩,⟨(R u127 Z3043 127),Z7635,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),(R (R Z4744 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),Z7122,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3761,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1191,(R (R Z4853 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1857,(R (R Z6294 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z521,(R (R Z4016 u8 8) u72 72),Z521,Z521⟩,⟨Z1370,Z5067,Z1370,Z1370⟩,⟨Z2041,Z6590,Z2041,Z2041⟩,⟨(R u120 Z2870 120),Z7498,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4313,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6848,Z2235,Z2235⟩,⟨(R u127 Z3242 127),Z7691,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1096,(R (R Z4770 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1752,Z6046,Z1752,Z1752⟩,⟨Z2466,(R (R Z7200 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3856,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 Z1236 120),(R (R Z4889 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z1885 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2612 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,⟨Z1404,Z5139,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6737,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2886 120),(R Z7532 u44 44),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4392 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2286,(R (R Z6932 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3323,(R Z7740 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,Z7803,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z4567,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5608,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2319 109),(R Z6970 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1139,(R (R Z4813 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1814 u103 103),Z6134,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),Z7317,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z477,(R (R Z3979 u8 8) u72 72),Z477,Z477⟩,⟨Z1323,Z4959,Z1323,Z1323⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R u62 Z2743 62),(R (R Z7462 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z594,Z4144,Z594,Z594⟩,⟨(R u60 Z1426 60),Z5223,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2176,(R Z6799 u44 44),Z2176,Z2176⟩,⟨(R (R Z2993 u124 124) u126 126),Z7583,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z991 20),Z4655,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1641,Z5712,Z1641,Z1641⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z267,Z3721,Z267,Z267⟩,⟨Z1167,(R (R Z4833 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1845,Z6218,Z1845,Z1845⟩,⟨(R u49 Z2527 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z503,(R (R Z4001 u8 8) u72 72),Z503,Z503⟩,⟨Z1351,Z5022,Z1351,Z1351⟩,⟨Z1990,Z6510,Z1990,Z1990⟩,⟨(R Z2810 u56 56),(R (R Z7484 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4199,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5251,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2211 u44 44),(R Z6828 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7653 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1007 20),(R (R Z4753 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7158,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1196,(R (R Z4861 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1861,(R (R Z6309 u16 16) u80 80),Z1861,Z1861⟩,⟨Z2575,(R (R (R Z7427 u16 16) u44 44) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z533,(R (R Z4021 u8 8) u72 72),Z533,Z533⟩,⟨Z1383,Z5091,Z1383,Z1383⟩,⟨(R u120 Z2068 120),(R Z6626 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2874 120),Z7506,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4322,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5424,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,(R Z6856 u44 44),Z2239,Z2239⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7705 u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z4774 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1757,Z6062,Z1757,Z1757⟩,⟨Z2473,(R Z7208 u44 44),Z2473,Z2473⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u29 Z1255 29),Z4910,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1920 u103 103),Z6362,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z557,(R Z4091 u103 103),Z557,Z557⟩,⟨Z1409,Z5148,Z1409,Z1409⟩,⟨Z2146,(R (R Z6764 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u120 Z2892 120),Z7537,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4439 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5512,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2292 u124 124),(R (R Z6936 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3333,(R Z7748 u44 44),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7767 u64 64),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4451,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1552 u126 126),Z5533,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2299 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3635,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1120,(R (R Z4779 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1763,Z6082,Z1763,Z1763⟩,⟨(R Z2484 u80 80),Z7278,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1278,Z4926,Z1278,Z1278⟩,⟨Z1934,Z6382,Z1934,Z1934⟩,⟨(R u120 Z2666 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z562,Z4099,Z562,Z562⟩,⟨Z1414,(R Z5166 u103 103),Z1414,Z1414⟩,⟨(R Z2159 u44 44),(R (R Z6783 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2942 u125 125),Z7552,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z7826 u44 44) u64 64),(R u65 Z28 65)⟩,⟨Z953,Z4595,Z953,Z953⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5619,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6994 u44 44),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1145,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1145,Z1145⟩,⟨Z1821,(R Z6165 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R (R Z7382 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z489,(R (R Z3989 u8 8) u72 72),Z489,Z489⟩,⟨Z1335,Z4979,Z1335,Z1335⟩,⟨Z1971,Z6454,Z1971,Z1971⟩,⟨(R u120 Z2764 120),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z605,Z4155,Z605,Z605⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5228,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2182,Z6806,Z2182,Z2182⟩,⟨(R u60 Z3007 60),(R Z7613 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z996 20),(R (R Z4737 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1654,(R Z5726 u103 103),Z1654,Z1654⟩,⟨(R u109 Z2362 109),Z7091,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z282,Z3737,Z282,Z282⟩,⟨Z1179,(R (R Z4842 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1850,Z6250,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z508,(R (R Z4007 u8 8) u72 72),Z508,Z508⟩,⟨Z1357,Z5059,Z1357,Z1357⟩,⟨Z2001,Z6546,Z2001,Z2001⟩,⟨(R u120 Z2820 120),Z7489,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4217,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5270,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2219,Z6834,Z2219,Z2219⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7672 u44 44) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1733,Z6006,Z1733,Z1733⟩,⟨Z2435,Z7185,Z2435,Z2435⟩⟩,⟨⟨(R Z322 u8 8),Z3816,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u20 Z1202 20),(R (R Z4870 u8 8) u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1866,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2587 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z543,(R (R Z4029 u8 8) u72 72),Z543,Z543⟩,⟨Z1391,Z5103,Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z6666,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2879 120),Z7516,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4344,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5456 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2272,(R Z6864 u44 44),Z2272,Z2272⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7718,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3363,(R Z7776 u44 44),(R u1 Z12 1)⟩,⟨Z901,(R Z4521 u103 103),Z901,Z901⟩,⟨(R u29 Z1556 29),(R Z5560 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),Z6950,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3642,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1128,(R (R Z4802 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1783,Z6106,Z1783,Z1783⟩,⟨(R u49 Z2490 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R u93 Z1292 93),Z4930,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,⟨(R u20 Z1418 20),Z5211,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2165,(R (R Z6787 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7571 u44 44),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z4603,Z980,Z980⟩,⟨(R Z1628 u64 64),Z5654,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7022,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,(R (R Z4826 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1828,Z6182,Z1828,Z1828⟩,⟨(R u113 Z2518 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z496,(R (R Z3994 u8 8) u72 72),Z496,Z496⟩,⟨Z1342,Z4995,Z1342,Z1342⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨(R u120 Z2776 120),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4163,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5238,Z1442,Z1442⟩,⟨Z2186,Z6813,Z2186,Z2186⟩,⟨(R u127 Z3037 127),(R Z7622 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),(R (R Z4741 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1658 u80 80),(R Z5763 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2383 45),(R Z7106 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z292,Z3758,Z292,Z292⟩,⟨Z1186,(R (R Z4850 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1854,Z6270,Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,(R (R Z4013 u8 8) u72 72),Z512,Z512⟩,⟨Z1362,Z5064,Z1362,Z1362⟩,⟨Z2031,Z6570,Z2031,Z2031⟩,⟨(R u120 Z2867 120),(R Z7494 u44 44),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z689,Z4228,Z689,Z689⟩,⟨(R u93 Z1484 93),(R Z5285 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,Z6842,Z2225,Z2225⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7684 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7196 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1870,(R (R Z6334 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z547,Z4052,Z547,Z547⟩,⟨Z1396,Z5109,Z1396,Z1396⟩,⟨(R u109 Z2115 109),(R Z6730 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2883 120),Z7522,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z750,Z4386,Z750,Z750⟩,⟨(R u29 Z1505 29),(R Z5465 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2279,Z6875,Z2279,Z2279⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7797 u44 44),(R u65 Z20 65)⟩,⟨Z929,Z4553,Z929,Z929⟩,⟨(R u93 Z1580 93),Z5601,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z6955,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3651,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1135,(R (R Z4806 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1800,Z6122,Z1800,Z1800⟩,⟨(R u49 Z2505 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z471,(R (R Z3975 u8 8) u72 72),Z471,Z471⟩,⟨Z1307,Z4955,Z1307,Z1307⟩,⟨Z1949,Z6418,Z1949,Z1949⟩,⟨(R Z2731 u125 125),(R (R Z7459 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4139,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5215,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2173,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2173,Z2173⟩,⟨(R u62 Z2965 62),Z7580,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R Z4627 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5673,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3716,Z256,Z256⟩,⟨Z1158,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨Z1837,Z6198,Z1837,Z1837⟩,⟨Z2522,(R (R Z7403 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z500,(R (R Z3998 u8 8) u72 72),Z500,Z500⟩,⟨Z1347,Z5005,Z1347,Z1347⟩,⟨Z1984,Z6494,Z1984,Z1984⟩,⟨Z2806,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z616 u80 80),Z4171,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5247,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2204,(R Z6822 u44 44),Z2204,Z2204⟩,⟨(R u127 Z3044 127),Z7637,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),(R (R Z4745 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),(R Z7144 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3762,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1192,(R (R Z4854 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1858,(R (R Z6298 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,(R (R (R Z4018 u8 8) u72 72) u103 103),Z522,Z522⟩,⟨Z1380,Z5088,Z1380,Z1380⟩,⟨(R Z2052 u8 8),Z6606,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u120 Z2871 120),(R Z7500 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z696,Z4314,Z696,Z696⟩,⟨(R u93 Z1489 93),Z5419,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,(R Z6849 u44 44),Z2236,Z2236⟩,⟨(R u127 Z3243 127),(R Z7696 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,(R (R Z4771 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1753,Z6050,Z1753,Z1753⟩,⟨Z2467,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3858,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 Z1242 120),Z4904,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z1905 109),Z6350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z554,Z4075,Z554,Z554⟩,⟨Z1406,(R Z5140 u103 103),Z1406,Z1406⟩,⟨Z2133,Z6742,Z2133,Z2133⟩,⟨(R u120 Z2888 120),Z7533,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4396,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5481 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2289 u124 124),(R (R Z6933 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3325,(R Z7741 u44 44),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z7809,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R Z4589 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5609 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2321 109),(R Z6975 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3674,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1140,(R (R Z4814 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z7318,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z478,(R (R Z3980 u8 8) u72 72),Z478,Z478⟩,⟨Z1327,Z4960,Z1327,Z1327⟩,⟨Z1961,Z6434,Z1961,Z1961⟩,⟨(R u62 Z2751 62),(R (R Z7463 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z595,Z4147,Z595,Z595⟩,⟨(R u20 Z1427 20),Z5224,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2177,Z6800,Z2177,Z2177⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7587 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z992 20),Z4656,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1643,(R Z5717 u103 103),Z1643,Z1643⟩,⟨(R u109 Z2356 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3722,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1169,(R (R Z4838 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1846,(R (R Z6234 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2528 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z504,(R (R Z4002 u8 8) u72 72),Z504,Z504⟩,⟨Z1353,Z5023,Z1353,Z1353⟩,⟨Z1996,Z6518,Z1996,Z1996⟩,⟨(R (R Z2812 u56 56) u63 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4201,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5253,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2212 u44 44),Z6829,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3061 60),Z7661,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1008 20),(R (R Z4754 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z7160,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z314,Z3767,Z314,Z314⟩,⟨Z1197,(R (R Z4862 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1862,(R (R Z6310 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z534,(R (R Z4022 u8 8) u72 72),Z534,Z534⟩,⟨Z1384,Z5093,Z1384,Z1384⟩,⟨(R u120 Z2070 120),(R Z6630 u44 44),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2875 120),Z7509,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4334,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2240,Z6857,Z2240,Z2240⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7706,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z4775 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1759,Z6066,Z1759,Z1759⟩,⟨Z2475,Z7209,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1260 29),Z4915,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1924,Z6365,Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z558,(R Z4092 u103 103),Z558,Z558⟩,⟨Z1410,(R Z5157 u103 103),Z1410,Z1410⟩,⟨Z2154,(R (R Z6779 u16 16) u80 80),Z2154,Z2154⟩,⟨(R u49 Z2895 49),(R Z7546 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4442,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5513 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2293 u124 124),(R (R Z6938 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3335,(R Z7749 u44 44),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7769 u44 44),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4483 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,(R Z5551 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2301 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3637,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1122,(R (R Z4799 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨(R Z2485 u80 80),(R (R Z7293 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z4927,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1936,Z6386,Z1936,Z1936⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7451 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z563,Z4103,Z563,Z563⟩,⟨(R u20 Z1415 20),Z5208,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2160 u44 44),(R (R Z6784 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2946,(R Z7556 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,(R (R Z7831 u44 44) u64 64),(R u65 Z29 65)⟩,⟨Z954,Z4596,Z954,Z954⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5626 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2329,(R Z7009 u44 44),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z4819 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1822,Z6170,Z1822,Z1822⟩,⟨(R u113 Z2514 113),Z7383,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z491,(R (R Z3990 u8 8) u72 72),Z491,Z491⟩,⟨Z1336,Z4980,Z1336,Z1336⟩,⟨Z1972,Z6458,Z1972,Z1972⟩,⟨Z2770,(R (R (R Z7470 u16 16) u44 44) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,⟨(R u60 Z1432 60),Z5229,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2183,Z6807,Z2183,Z2183⟩,⟨(R u60 Z3008 60),(R Z7614 u44 44),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R (R Z4738 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1655 u80 80),Z5733,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2364 109),(R Z7094 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z283,Z3739,Z283,Z283⟩,⟨Z1180,(R (R Z4843 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1851,Z6254,Z1851,Z1851⟩,⟨(R u113 Z2550 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,(R (R Z4008 u8 8) u72 72),Z509,Z509⟩,⟨Z1358,Z5060,Z1358,Z1358⟩,⟨Z2002,Z6554,Z2002,Z2002⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7490,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4220,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),(R Z5277 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2222,Z6839,Z2222,Z2222⟩,⟨(R u62 Z3176 62),Z7673,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,Z6014,Z1734,Z1734⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),Z3818,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,(R (R Z4871 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1867,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1867,Z1867⟩,⟨(R u49 Z2589 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z544,(R (R Z4031 u8 8) u72 72),Z544,Z544⟩,⟨Z1393,Z5106,Z1393,Z1393⟩,⟨(R u45 Z2095 45),Z6674,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2880 120),Z7518,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4348,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5457,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,(R (R Z6868 u44 44) u64 64),Z2273,Z2273⟩,⟨(R u127 Z3300 127),(R Z7722 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R Z7779 u44 44),(R u1 Z15 1)⟩,⟨Z908,(R Z4523 u103 103),Z908,Z908⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6952 u44 44),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z189 u72 72),Z3644,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1132,(R (R Z4803 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1788,(R (R Z6110 u16 16) u80 80),Z1788,Z1788⟩,⟨(R u49 Z2492 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,⟨(R u93 Z1293 93),Z4932,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1945,Z6406,Z1945,Z1945⟩,⟨(R u113 Z2719 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z568,Z4132,Z568,Z568⟩,⟨Z1419,Z5212,Z1419,Z1419⟩,⟨Z2166,(R (R Z6788 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7572,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),Z4604,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5655 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2333 45),(R Z7026 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1151,(R (R Z4827 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1830,Z6186,Z1830,Z1830⟩,⟨(R u113 Z2519 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z497,(R (R Z3995 u8 8) u72 72),Z497,Z497⟩,⟨Z1344,Z4997,Z1344,Z1344⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,⟨Z2779,(R (R Z7474 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z613 u80 80),Z4164,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R Z5239 u103 103),Z1445,Z1445⟩,⟨Z2187,Z6815,Z2187,Z2187⟩,⟨(R u127 Z3038 127),(R Z7629 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R (R Z4742 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1659,Z5769,Z1659,Z1659⟩,⟨(R u45 Z2384 45),(R Z7111 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1187,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1855,Z6278,Z1855,Z1855⟩,⟨(R u113 Z2554 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,(R (R Z4014 u8 8) u72 72),Z518,Z518⟩,⟨Z1368,(R Z5065 u103 103),Z1368,Z1368⟩,⟨Z2032,Z6578,Z2032,Z2032⟩,⟨(R u120 Z2868 120),Z7495,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4231,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5286 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z6843,Z2229,Z2229⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7686 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R (R Z4763 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1749,Z6038,Z1749,Z1749⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7197 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R (R Z4883 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1871,(R (R Z6338 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,⟨Z1401,Z5116,Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z6734,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2884 120),(R Z7524 u44 44),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4388,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5473 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2281,(R Z6877 u64 64),Z2281,Z2281⟩,⟨Z3319,(R Z7734 u44 44),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z7798 u44 44),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4556,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1581 93),Z5602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2317 109),Z6956,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3656,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1137,(R (R Z4807 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1812 u103 103),Z6126,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z472,(R (R Z3976 u8 8) u72 72),Z472,Z472⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨Z1951,(R Z6422 u44 44),Z1951,Z1951⟩,⟨Z2734,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4140,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1423 60),Z5216,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2174,Z6793,Z2174,Z2174⟩,⟨Z2982,(R Z7581 u44 44),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R Z4628 u103 103),Z988,Z988⟩,⟨Z1637,(R Z5680 u103 103),Z1637,Z1637⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7072 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z264,Z3718,Z264,Z264⟩,⟨Z1160,(R (R Z4831 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1839 u44 44),Z6202,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2523 49),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z501,(R (R Z3999 u8 8) u72 72),Z501,Z501⟩,⟨Z1348,(R Z5013 u103 103),Z1348,Z1348⟩,⟨Z1986,Z6498,Z1986,Z1986⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7481 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4194,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),Z5249,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2209,Z6823,Z2209,Z2209⟩,⟨(R Z3049 u124 124),Z7640,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3553,Z87,Z87⟩,⟨(R u20 Z1005 20),(R (R Z4746 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),(R Z7151 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3763,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1193,(R (R Z4859 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1859,(R (R Z6302 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z530,(R (R (R Z4019 u8 8) u72 72) u103 103),Z530,Z530⟩,⟨Z1381,Z5089,Z1381,Z1381⟩,⟨(R (R Z2053 u8 8) u56 56),Z6614,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2872 120),Z7501,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4316,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z5422,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,Z6850,Z2237,Z2237⟩,⟨(R u127 Z3244 127),Z7699,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z4772 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1755,Z6054,Z1755,Z1755⟩,⟨Z2469,Z7205,Z2469,Z2469⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3859,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4906,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z1906 109),Z6354,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,⟨Z1407,Z5141,Z1407,Z1407⟩,⟨Z2136,(R (R Z6749 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u120 Z2889 120),Z7535,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z776,Z4428,Z776,Z776⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5482 u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2290,(R (R Z6934 u16 16) u80 80),Z2290,Z2290⟩,⟨Z3327,Z7742,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7816 u64 64),(R u65 Z25 65)⟩,⟨Z934,(R Z4591 u103 103),Z934,Z934⟩,⟨(R u93 Z1591 93),Z5610,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2322 109),Z6979,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1142,(R (R Z4815 u8 8) u72 72),Z1142,Z1142⟩,⟨(R Z1817 u103 103),Z6146,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),(R Z7331 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z483,(R (R Z3982 u8 8) u72 72),Z483,Z483⟩,⟨Z1329,Z4969,Z1329,Z1329⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,⟨(R u62 Z2754 62),(R (R Z7466 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5225,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2178,Z6801,Z2178,Z2178⟩,⟨(R (R Z2995 u124 124) u126 126),Z7606,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z993 20),(R (R Z4733 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1645,Z5718,Z1645,Z1645⟩,⟨(R u109 Z2357 109),Z7082,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3724,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1170,(R (R Z4839 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1847,Z6238,Z1847,Z1847⟩,⟨(R u49 Z2530 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,(R (R Z4004 u8 8) u72 72),Z505,Z505⟩,⟨Z1354,(R Z5030 u103 103),Z1354,Z1354⟩,⟨Z1998,Z6534,Z1998,Z1998⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7486 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4204,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1468 29),Z5259,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2213 u44 44),Z6830,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7667 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1009 20),(R (R Z4755 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7162 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z318,Z3773,Z318,Z318⟩,⟨Z1198,(R (R Z4863 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1863,(R (R Z6313 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z536,(R (R Z4023 u8 8) u72 72),Z536,Z536⟩,⟨Z1385,(R Z5094 u103 103),Z1385,Z1385⟩,⟨(R u120 Z2073 120),(R (R Z6650 u44 44) u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2876 120),(R Z7511 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z722,Z4336,Z722,Z722⟩,⟨(R u93 Z1496 93),Z5436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z6858,Z2241,Z2241⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7711 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z1116,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1116,Z1116⟩,⟨Z1760,Z6070,Z1760,Z1760⟩,⟨Z2478,Z7267,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1261 29),Z4922,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1925,Z6366,Z1925,Z1925⟩,⟨Z2628,(R (R (R Z7446 u16 16) u44 44) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z559,Z4095,Z559,Z559⟩,⟨Z1411,Z5158,Z1411,Z1411⟩,⟨Z2156,(R (R Z6780 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z7547 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4443,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5515,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2294 u124 124),(R (R (R Z6939 u16 16) u44 44) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3337,(R (R Z7753 u44 44) u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,Z7770,(R u1 Z6 1)⟩,⟨(R u20 Z894 20),Z4487,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),Z5552,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),Z6946,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z176,Z3639,Z176,Z176⟩,⟨Z1124,(R (R Z4800 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1770,Z6090,Z1770,Z1770⟩,⟨(R Z2486 u80 80),(R (R Z7296 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z4928,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1937,Z6394,Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,Z4104,Z564,Z564⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨(R Z2162 u44 44),(R (R Z6785 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7565 u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7833,(R u65 Z30 65)⟩,⟨Z962,Z4599,Z962,Z962⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨(R u45 Z2330 45),(R Z7017 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1147,(R (R Z4820 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1824,(R (R Z6173 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2515 113),(R Z7397 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z492,(R (R Z3991 u8 8) u72 72),Z492,Z492⟩,⟨Z1337,Z4991,Z1337,Z1337⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,⟨(R u120 Z2772 120),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z607,(R Z4159 u103 103),Z607,Z607⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5230,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2184,(R Z6811 u44 44),Z2184,Z2184⟩,⟨(R u60 Z3009 60),(R (R Z7617 u44 44) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),(R (R Z4739 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1656 u80 80),Z5754,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2381 u126 126),(R Z7100 u44 44),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z290,Z3741,Z290,Z290⟩,⟨Z1181,(R (R Z4844 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1852,Z6258,Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,(R (R Z4011 u8 8) u72 72),Z510,Z510⟩,⟨Z1359,Z5061,Z1359,Z1359⟩,⟨Z2003,Z6562,Z2003,Z2003⟩,⟨(R u127 Z2828 127),Z7491,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z671,(R Z4223 u103 103),Z671,Z671⟩,⟨(R u29 Z1477 29),Z5278,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z6840,Z2223,Z2223⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7677 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,(R Z6026 u64 64),Z1735,Z1735⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7191 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R Z325 u8 8),Z3820,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u20 Z1206 20),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1868,(R (R Z6326 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u49 Z2591 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z545,(R (R Z4032 u8 8) u72 72),Z545,Z545⟩,⟨Z1394,(R Z5107 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2096 45),Z6690,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2881 120),Z7519,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4369,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5458,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2275,Z6869,Z2275,Z2275⟩,⟨(R u120 Z3310 120),(R Z7726 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R (R Z7781 u44 44) u64 64),(R u1 Z18 1)⟩,⟨Z926,Z4527,Z926,Z926⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),Z6953,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3645,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1133,(R (R Z4804 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1789,Z6114,Z1789,Z1789⟩,⟨(R u49 Z2494 49),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,⟨(R u93 Z1299 93),Z4952,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1946,Z6410,Z1946,Z1946⟩,⟨(R u113 Z2720 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z573,Z4134,Z573,Z573⟩,⟨(R u60 Z1420 60),Z5213,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2170,(R (R Z6790 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7575,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u84 84),(R Z4623 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5658,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1154,(R (R Z4828 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1831,Z6190,Z1831,Z1831⟩,⟨(R u113 Z2520 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z498,(R (R Z3996 u8 8) u72 72),Z498,Z498⟩,⟨Z1345,Z5003,Z1345,Z1345⟩,⟨Z1981,Z6478,Z1981,Z1981⟩,⟨(R Z2785 u126 126),(R (R Z7476 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4167,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z5240,Z1451,Z1451⟩,⟨Z2188,(R Z6817 u64 64),Z2188,Z2188⟩,⟨(R u127 Z3042 127),(R Z7631 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5790 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),(R Z7117 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3760,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1190,(R (R Z4852 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1856,Z6282,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,(R (R Z4015 u8 8) u72 72),Z519,Z519⟩,⟨Z1369,Z5066,Z1369,Z1369⟩,⟨Z2035,Z6586,Z2035,Z2035⟩,⟨(R u120 Z2869 120),Z7496,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4235,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),Z5298,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2232,(R Z6847 u64 64),Z2232,Z2232⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7688,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4769 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1750,(R (R Z6042 u16 16) u80 80),Z1750,Z1750⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7199 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 Z1231 120),(R (R Z4884 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z1873 45),(R (R Z6342 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2605 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z550,Z4062,Z550,Z550⟩,⟨Z1402,Z5118,Z1402,Z1402⟩,⟨(R u109 Z2121 109),Z6735,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2885 120),Z7525,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4390 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5474,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2283,Z6903,Z2283,Z2283⟩,⟨Z3320,Z7735,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z7801 u44 44),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R Z4559 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2318 109),(R Z6958 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,(R (R Z4808 u8 8) u72 72),Z1138,Z1138⟩,⟨(R Z1813 u103 103),Z6130,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z475,(R (R Z3978 u8 8) u72 72),Z475,Z475⟩,⟨Z1317,(R Z4958 u103 103),Z1317,Z1317⟩,⟨Z1954,Z6426,Z1954,Z1954⟩,⟨(R u62 Z2742 62),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z593,Z4143,Z593,Z593⟩,⟨Z1425,Z5222,Z1425,Z1425⟩,⟨Z2175,Z6795,Z2175,Z2175⟩,⟨Z2992,Z7582,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z990 20),Z4651,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1639,Z5693,Z1639,Z1639⟩,⟨(R u45 Z2338 45),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z265,Z3719,Z265,Z265⟩,⟨Z1165,(R (R Z4832 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1840 u44 44),Z6210,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2525 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z502,(R (R Z4000 u8 8) u72 72),Z502,Z502⟩,⟨Z1349,(R Z5021 u103 103),Z1349,Z1349⟩,⟨Z1987,Z6502,Z1987,Z1987⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z618,Z4196,Z618,Z618⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5250 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2210 u44 44),Z6826,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3054 60),(R Z7645 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),(R (R Z4751 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5974,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),(R Z7154 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3764,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1195,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1195,Z1195⟩,⟨Z1860,(R (R Z6306 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2574,(R (R Z7424 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z531,(R (R (R Z4020 u8 8) u72 72) u103 103),Z531,Z531⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨Z2067,Z6622,Z2067,Z2067⟩,⟨(R u120 Z2873 120),(R Z7505 u44 44),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4318,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5423 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2238,(R Z6855 u64 64),Z2238,Z2238⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7702,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z4773 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1756,Z6058,Z1756,Z1756⟩,⟨Z2472,Z7206,Z2472,Z2472⟩⟩,⟨⟨(R Z352 u103 103),Z3860,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1254,Z4909,Z1254,Z1254⟩,⟨(R u109 Z1917 109),Z6358,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,⟨Z1408,Z5142,Z1408,Z1408⟩,⟨Z2145,(R Z6757 u44 44),Z2145,Z2145⟩,⟨(R u120 Z2890 120),Z7536,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4436,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5511,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2291 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3331,Z7743,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,(R Z7818 u44 44),(R u65 Z26 65)⟩,⟨Z936,(R Z4592 u103 103),Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5617 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2324 109),(R Z6981 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z218,Z3677,Z218,Z218⟩,⟨Z1143,(R (R Z4816 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1818,Z6150,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z7343,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z486,(R (R Z3983 u8 8) u72 72),Z486,Z486⟩,⟨Z1330,Z4970,Z1330,Z1330⟩,⟨Z1963,Z6442,Z1963,Z1963⟩,⟨(R Z2757 u56 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z600,Z4151,Z600,Z600⟩,⟨(R u60 Z1429 60),Z5226,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2179,Z6803,Z2179,Z2179⟩,⟨(R (R Z2998 u124 124) u126 126),Z7607,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z994 20),(R (R Z4734 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1650,Z5719,Z1650,Z1650⟩,⟨(R u109 Z2359 109),Z7084,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3733,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1172,(R (R Z4840 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1848,Z6242,Z1848,Z1848⟩,⟨(R u49 Z2531 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z506,(R (R Z4005 u8 8) u72 72),Z506,Z506⟩,⟨Z1355,Z5042,Z1355,Z1355⟩,⟨Z1999,Z6538,Z1999,Z1999⟩,⟨(R u120 Z2817 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4208,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5260 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2214 u44 44),(R Z6832 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7668 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R (R Z4756 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u109 Z2421 109),(R Z7169 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z320,Z3811,Z320,Z320⟩,⟨Z1199,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1199,Z1199⟩,⟨Z1864,(R (R Z6314 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z539,(R (R Z4024 u8 8) u72 72),Z539,Z539⟩,⟨Z1388,Z5095,Z1388,Z1388⟩,⟨(R (R Z2078 u72 72) u103 103),Z6658,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2877 120),Z7513,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z724,(R Z4338 u103 103),Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),Z5447,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2269,(R Z6862 u64 64),Z2269,Z2269⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7712 u44 44),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z1117,(R (R Z4777 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1761,(R Z6074 u44 44),Z1761,Z1761⟩,⟨Z2482,(R Z7271 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1266 29),Z4923,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1930,(R Z6374 u44 44),Z1930,Z1930⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z7447 u16 16) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z560,Z4096,Z560,Z560⟩,⟨Z1412,Z5159,Z1412,Z1412⟩,⟨(R Z2157 u44 44),(R (R Z6781 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),(R Z7548 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4444,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5523,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29754 ok29754)
