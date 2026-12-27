import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29883 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677491246) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 9372062969021915398174) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123159329734800) (lf 9150548936441364922432) (lf 123159329734800) (lf 123159329734800)) (lf 113039213253971785714155574)) (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 7895990184446622285868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8523604055) (lf 114358336749576) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 114908697043081) (lf 8855247882485865283600) (lf 114908697043081) (lf 114908697043081)) (node (lf 516139) (lf 7822239238048180518958) (lf 516139) (lf 516139)) (node (lf 16577781959) (lf 9002758795676143108132) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 1288063580368977934) (lf 7822203200455068467230) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1035945575395639430) (lf 116560312827956) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203773485231) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 963869287243235380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 7896017203845363302440) (lf 128104447385737) (lf 128104447385737)) (node (lf 1531287650685304900) (lf 1144037459110920264) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 135805189939383)) (node (node (lf 5167521805) (lf 6346391609265000529936) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412501) (lf 7527091331768779194412) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843409) (lf 1146892) (lf 1843409) (lf 1843409)) (lf 3244303)) (node (node (lf 5704425477) (lf 9371810759746200797200) (lf 5704425477) (lf 5704425477)) (node (lf 4362592287) (lf 7896125293534955274286) (lf 4362592287) (lf 4362592287)) (node (lf 9150666052579048063144) (lf 127554489745446) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424597)) (node (node (lf 1843393) (lf 9371756724247253647390) (lf 1843393) (lf 1843393)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (lf 16175194349) (lf 954870333050617872))) (node (node (node (lf 13221798021) (lf 1080963977066709046) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 9371810772940340330536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426780905495) (lf 136353669906516) (lf 65426780905495) (lf 65426780905495)) (lf 16712114409)) (node (node (lf 918828891648401540) (lf 756683907067609104) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 112161729380396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990819) (lf 1163278) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 47832447049751) (lf 8855391997673941401616) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 9371909855430677545006) (lf 17114325151) (lf 17114325151)) (node (lf 7584194667) (lf 1998964) (lf 7584194667) (lf 7584194667)) (lf 3162467)) (node (node (lf 95119098552453) (lf 9371810767442782191646) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082885) (lf 139650191573046) (lf 114912724082885) (lf 114912724082885)) (lf 16577880243) (lf 1116982328389730334))) (node (node (node (lf 13355901063) (lf 131948912115747) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 9371900844932887904296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 190221820510282) (lf 9371954913417183887446) (lf 190221820510282) (lf 190221820510282)) (lf 1148553160883421374)) (node (node (lf 783713206245908614) (lf 9150359758868735950864) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974220161174) (lf 8265105209906579554348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443547845) (lf 90170020102166) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 100615985488007) (lf 9371702681051725103134) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994218402152620) (lf 127556637229126) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3482023)) (node (node (lf 30239724199943) (lf 123155906297886) (lf 30239724199943) (lf 30239724199943)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641074869) (lf 918828887084204067)))) (node (node (node (node (lf 1204357) (lf 1116988376039227438) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 8264916056523206393896) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 13690830920) (lf 1728595) (lf 1728595)) (lf 140204444672231)) (node (node (lf 11476770955) (lf 1008922875703066708) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9371729710346070769708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17114603743) (lf 107761266884616) (lf 17114603743) (lf 17114603743)) (lf 3260675)) (node (node (lf 1543675923) (lf 819734301850910736) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 9150404811357684154414) (lf 1548459) (lf 1548459)) (node (lf 66528037642313) (lf 129753378816036) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 10671546511) (lf 9150368773764572102686) (lf 10671546511) (lf 10671546511)) (node (lf 40136939708425) (lf 136351522422836) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788374702) (lf 1597475))) (node (node (node (lf 1409392645) (lf 1080962877555081268) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 9371756729744811786280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117112149942421) (lf 131955086458956) (lf 117112149942421) (lf 117112149942421)) (lf 9150697582724241866934)) (node (node (lf 5167751181) (lf 7084261372214724771856) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 114358605185036) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 14295408787) (lf 1116971880478736400) (lf 14295408787) (lf 14295408787)) (node (lf 8523341879) (lf 116559910174766) (lf 8523341879) (lf 8523341879)) (node (lf 1117024664621449384) (lf 9003056034351061729318) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359067)) (node (node (lf 319523) (lf 7896026205547059920926) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 9371810780636921724982) (lf 15772246155) (lf 15772246155)) (lf 16175194321) (lf 1116982327450206224))) (node (node (node (lf 1543626759) (lf 12885426211) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 1144006672785145896) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164759) (lf 136353804124246) (lf 135804116164759) (lf 135804116164759)) (lf 3113076)) (node (node (lf 25840603766799) (lf 8855193839290336739344) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691405335) (lf 9150503889449974857772) (lf 3691405335) (lf 3691405335)) (node (lf 7047258149) (lf 114358739402766) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 10671546515) (lf 9372062961325334003728) (lf 10671546515) (lf 10671546515)) (node (lf 1581245) (lf 9150666020136072118318) (lf 1581245) (lf 1581245)) (node (lf 7584194605) (lf 134155988795496) (lf 7584194605) (lf 7584194605)) (lf 3309923)) (node (node (lf 125905424130181) (lf 1008893184392626206) (lf 125905424130181) (lf 125905424130181)) (node (lf 130306155323589) (lf 9150548930943806783542) (lf 130306155323589) (lf 130306155323589)) (lf 8121131123) (lf 810740295393411107))) (node (node (node (lf 40134926016521) (lf 1008918477656555596) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 8855446054063609479208) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827027) (lf 9372063005305799114848) (lf 1827027) (lf 1827027)) (lf 17114734817)) (node (node (lf 44531361898509) (lf 7084333429808762830864) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362526773) (lf 9371954890327439704108) (lf 4362526773) (lf 4362526773)) (node (lf 7047274535) (lf 114359276273686) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 7896026205551422750854) (lf 7084324430306089467934) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311429) (lf 8855301945472603127860) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 135253218738246) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 88859811120685952352403462) (lf 8855392005370522796062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388905489) (lf 117660629778496) (lf 44535388905489) (lf 44535388905489)) (lf 1117027414004367540) (lf 963864884028997667)))) (node (node (node (node (lf 1204359) (lf 864790095440904244) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 6715398561528040243240) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309199059) (lf 14362001480) (lf 16309199059) (lf 16309199059)) (lf 136905775440055)) (node (node (lf 13624500363) (lf 1117010366271782998) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 1144037465621446814) (lf 127552476479496) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3416479)) (node (node (lf 12013723795) (lf 8855256889685120040976) (lf 12013723795) (lf 12013723795)) (node (lf 104466222563498) (lf 7822284274044454305838) (lf 104466222563498) (lf 104466222563498)) (node (lf 108807456308923179341512744) (lf 9003056033251550101540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457353)) (node (node (lf 999903581552427150) (lf 810734799177547806) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729796874309) (lf 9150548929844295155764) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946281) (lf 810737552788455440))) (node (node (node (lf 10000343173) (lf 864791194952532022) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 100066832859176) (lf 3154485291) (lf 3154485291)) (node (lf 990909030104334484) (lf 8265105227498765598796) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528440393833)) (node (node (lf 112711552835723) (lf 7822131135164449013776) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 105564659515436) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925351) (lf 135249326424076) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 14295670933) (lf 9150503874056812068880) (lf 14295670933) (lf 14295670933)) (node (lf 12953575607) (lf 136351119769646) (lf 12953575607) (lf 12953575607)) (node (lf 7449960523) (lf 1704016) (lf 7449960523) (lf 7449960523)) (lf 3539291)) (node (node (lf 1368227) (lf 9371765731446508404766) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 112162400469046) (lf 59928551710733) (lf 59928551710733)) (lf 1085498367919587536) (lf 810737553727979550))) (node (node (node (lf 9597689991) (lf 954868679756480547) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 117659019165736) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951430) (lf 139653010145376) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1720444884563640414)) (node (node (lf 96216999387271) (lf 6641602564839673528336) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778560549) (lf 91269397528596) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 12282224791) (lf 6715371534432717832222) (lf 12282224791) (lf 12282224791)) (node (lf 614467) (lf 819754093060210740) (lf 614467) (lf 614467)) (node (lf 132507057873101) (lf 134156391448686) (lf 132507057873101) (lf 132507057873101)) (lf 3342701)) (node (node (lf 125906229436549) (lf 112160789856286) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306960629957) (lf 9150666024534118629430) (lf 130306960629957) (lf 130306960629957)) (lf 66528305913909) (lf 954870334661230632))) (node (node (node (lf 11342520455) (lf 14227767363) (lf 11342520455) (lf 11342520455)) (node (lf 11142328842320922066958) (lf 9372026945722454507560) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101305045) (lf 76974940848136) (lf 15101305045) (lf 15101305045)) (lf 16711950529)) (node (node (lf 10035389073414974177288) (lf 7895990169053459496976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120705079) (lf 98967723868206) (lf 8120705079) (lf 8120705079)) (node (lf 6912794663) (lf 108861718052886) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 1220745) (lf 7895981169550786134046) (lf 1220745) (lf 1220745)) (node (lf 1026937276495052932) (lf 1080962874132201524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324271) (lf 134154378182736) (lf 69826438324271) (lf 69826438324271)) (lf 3375485)) (node (node (lf 100616656707719) (lf 8855401012569777553438) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192777) (lf 139650862661696) (lf 62128917192777) (lf 62128917192777)) (lf 69827109511255) (lf 1008913530458210348)))) (node (node (node (node (lf 1335435) (lf 12080144436) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 9371729708147047514152) (lf 7046766601) (lf 7046766601)) (node (lf 16309182611) (lf 17046683720) (lf 16309182611) (lf 16309182611)) (lf 135805995245751)) (node (node (lf 3020005387) (lf 1144037463741677664) (lf 3020005387) (lf 3020005387)) (node (lf 16308920467) (lf 8855247897879028072492) (lf 16308920467) (lf 16308920467)) (node (lf 193520556818512) (lf 82472767504396) (lf 193520556818512) (lf 193520556818512)) (lf 3547567)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 105565801316524) (lf 11677532206) (lf 105565801316524) (lf 105565801316524)) (node (lf 132506789388457) (lf 135251071254566) (lf 132506789388457) (lf 132506789388457)) (lf 3342667)) (node (node (lf 12953313425) (lf 7896017198347805163550) (lf 12953313425) (lf 12953313425)) (node (lf 12101532530700077023300) (lf 9150666023434607001652) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1657386792662171728) (lf 918813493921341456))) (node (node (node (lf 11074117765) (lf 963870386754863158) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 9371765736944066543656) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269653250196) (lf 9150593979034708475980) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1693419988264583272)) (node (node (lf 112711552835717) (lf 6346436645261274316816) (lf 112711552835717) (lf 112711552835717)) (node (lf 846776247694688404) (lf 9150449846254446313516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990891) (lf 90169483231246) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 30238650327059) (lf 123154966773776) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292319) (lf 9371900848231422787630) (lf 12819292319) (lf 12819292319)) (node (lf 16040943819) (lf 134154378182736) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 29140078370853) (lf 7896071241543333707806) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 1116998271643877440) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 139649252048936) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553853078) (lf 9371909876321398472788) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783983)) (node (node (lf 6420178585566483398790) (lf 7527046280379342618640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322663) (lf 8265096202707324796972) (lf 135802505322663) (lf 135802505322663)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 14429905047) (lf 92369580261406) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 132507057823917) (lf 129755526299716) (lf 132507057823917) (lf 132507057823917)) (lf 3309935)) (node (node (lf 8412526037914533249156) (lf 9150503881753393463326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8117504253868195217548) (lf 1144019866924679232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641320629) (lf 783720904101576748))) (node (node (node (lf 11342585993) (lf 15033172035) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971431) (lf 7084333445201925619756) (lf 131403384971431) (lf 131403384971431)) (node (lf 1826911) (lf 90169080578056) (lf 1826911) (lf 1826911)) (lf 139654621561024)) (node (node (lf 9731956877) (lf 6715425569931664982032) (lf 9731956877) (lf 9731956877)) (node (lf 8120606761) (lf 9371756733043346669614) (lf 8120606761) (lf 8120606761)) (node (lf 15638257831) (lf 134150485868566) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 2326540) (lf 9371720695450234617886) (lf 2326540) (lf 2326540)) (node (lf 127008023044231) (lf 7896125296833490157620) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192090799) (lf 134155988795496) (lf 132507192090799) (lf 132507192090799)) (lf 3473789)) (node (node (lf 127005338427527) (lf 9150593953745941037086) (lf 127005338427527) (lf 127005338427527)) (node (lf 132506252353741) (lf 9150539929242110165056) (lf 132506252353741) (lf 132506252353741)) (lf 69826975260727) (lf 1144008874291871788))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963865983540641827) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 6715389554328785485864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898653840) (lf 9371909865326282195008) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 140204444672243)) (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 8264925065921484406828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6376054815) (lf 1114120) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 14026940557) (lf 9150395787665754980368) (lf 14026940557) (lf 14026940557)) (node (lf 172627486720042) (lf 7896026214343152943150) (lf 172627486720042) (lf 172627486720042)) (node (lf 16577781927) (lf 114360215797796) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1288081172555022350) (lf 7895990176750040891422) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203773452463) (lf 3408255))) (node (node (node (lf 1089541) (lf 1008905279020367907) (lf 1089541) (lf 1089541)) (node (lf 92919873962120) (lf 8264952085320225423400) (lf 92919873962120) (lf 92919873962120)) (node (lf 1531270608053633044) (lf 116561923440716) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 9372063017957968363734)) (node (node (lf 42334217707533) (lf 6420178585559972954128) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557072917) (lf 100067101294636) (lf 3557072917) (lf 3557072917)) (node (lf 942183) (lf 135249326424076) (lf 942183) (lf 942183)) (lf 3408145)) (node (node (lf 5704687637) (lf 918813493921644560) (lf 5704687637) (lf 5704687637)) (node (lf 8523358271) (lf 8265060175009817395246) (lf 8523358271) (lf 8523358271)) (node (lf 1080992019110461608) (lf 129753513033766) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539285)) (node (node (lf 123158188507280) (lf 7084369466302363254814) (lf 123158188507280) (lf 123158188507280)) (node (lf 12175328511995280900106) (lf 8265006136212335362102) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 132507192107217) (lf 963849490866397200))) (node (node (node (lf 7231862348606289805445) (lf 1116992774085738550) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 918826688061177896) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 139652204838996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905708437736)) (node (node (lf 1171471) (lf 7527028265980833103888) (lf 1171471) (lf 1171471)) (node (lf 1098981675319459988) (lf 7896125292435443646508) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8929278100447367282850) (lf 127552879132686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 10256777044239291965458) (lf 9150539902853831098384) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 7315742765) (lf 2015350) (lf 7315742765) (lf 7315742765)) (lf 3195235)) (node (node (lf 125905692598437) (lf 918821190503039006) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082829) (lf 8265096208204882935862) (lf 114912724082829) (lf 114912724082829)) (lf 16309182643) (lf 1144003926154002462))) (node (node (node (lf 13356032135) (lf 13691805772) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 8265105207707556298792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827037) (lf 9150666042126304673878) (lf 1827037) (lf 1827037)) (lf 17114800369)) (node (node (lf 783713206178758790) (lf 9371720687753653223440) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107986125593821334) (lf 9150548925446248644652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443547813) (lf 9076536757075279380502) (lf 16443547813) (lf 16443547813)) (lf 3408175)) (node (node (lf 118208171532423) (lf 6420241643651337650206) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681115943859833552900) (lf 7822284277342989189172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080994218401956012) (lf 129755660517446) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3539313)) (node (node (lf 56628540203047) (lf 131951999451166) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 9150503900445091135552) (lf 1712209) (lf 1712209)) (lf 134705544077493) (lf 11544059948)))) (node (node (node (node (lf 1335429) (lf 1144009973803499566) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 9150359772062875484200) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839167571) (lf 1008918473160097864) (lf 5839167571) (lf 5839167571)) (lf 140204444672215)) (node (node (lf 13624254603) (lf 1008922877850550356) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 17114587351) (lf 108860778528776) (lf 17114587351) (lf 17114587351)) (lf 3293443)) (node (node (lf 3422724115) (lf 7527091316375616405520) (lf 3422724115) (lf 3422724115)) (node (lf 1564851) (lf 9371765740242601426990) (lf 1564851) (lf 1564851)) (node (lf 66528037642281) (lf 108862657576996) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 14966579351) (lf 9371729702649489375262) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 139650057355316) (lf 57729796874311) (lf 57729796874311)) (lf 1144046262788341934) (lf 734173610343907344))) (node (node (node (lf 2483200005) (lf 1116991674574110772) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580040) (lf 7084369471799921393704) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206597) (lf 136353133035596) (lf 134705007206597) (lf 134705007206597)) (lf 9372063017957162926262)) (node (node (lf 81000834017446539126980612) (lf 711647910793822224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990885) (lf 9076734909961325903884) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 117110136283283) (lf 112159850332176) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 117659421818926) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 1605700) (lf 7449976939) (lf 7449976939)) (lf 3391835)) (node (node (lf 352291) (lf 8264961087021922041886) (lf 352291) (lf 352291)) (node (lf 1053954476615417994) (lf 12214403126) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16175177961) (lf 756694358199435294))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 112161460944936) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804653068487) (lf 139652339056726) (lf 135804653068487) (lf 135804653068487)) (lf 3113068)) (node (node (lf 25840603750411) (lf 9150341744470226436112) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691307031) (lf 9371864818334892130348) (lf 3691307031) (lf 3691307031)) (node (lf 7852630117) (lf 9076734911060837531662) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 12282159251) (lf 6346436652957855711262) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 9372026949020989390894) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 130857722298476) (lf 7315693613) (lf 7315693613)) (lf 3211625)) (node (node (lf 99517413499013) (lf 1080950779504295966) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 8855446061760190873654) (lf 114912724033677) (lf 114912724033677)) (lf 7852679253) (lf 810740302842593320))) (node (node (node (lf 9740061023700435124228) (lf 1008918479804039244) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049777679) (lf 9150593959243499175976) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827019) (lf 76974940848136) (lf 1827019) (lf 1827019)) (lf 17114734785)) (node (node (lf 44531361898505) (lf 7527055287578597376016) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421737) (lf 9150666019036560490540) (lf 3691421737) (lf 3691421737)) (node (lf 7986864231) (lf 1228822) (lf 7986864231) (lf 7986864231)) (lf 3178809)) (node (node (lf 1237141) (lf 7527046288075924013086) (lf 1237141) (lf 1237141)) (node (lf 1026937276964839618) (lf 9150449850652492824628) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574827) (lf 127557308317776) (lf 69826572574827) (lf 69826572574827)) (lf 3449251)) (node (node (lf 100617059377319) (lf 9150539910550412492830) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192781) (lf 123158187999296) (lf 62128917192781) (lf 62128917192781)) (lf 1103514964915290292) (lf 963864889196724268)))) (node (node (node (node (lf 1335431) (lf 918833285130780707) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 95668786282536) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 15033172040) (lf 14295916691) (lf 14295916691)) (lf 136905775308983)) (node (node (lf 909820592747806859) (lf 1080987066810892384) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308936883) (lf 7822230229749414133804) (lf 16308936883) (lf 16308936883)) (node (lf 1843297) (lf 134149546344456) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 14161207443) (lf 9150404794865009737744) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 136905372803303) (lf 114360350015526) (lf 136905372803303) (lf 136905372803303)) (lf 3162443)) (node (node (lf 1302673) (lf 7527082316872943042590) (lf 1302673) (lf 1302673)) (node (lf 44535120437257) (lf 9371909858729212428340) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946257) (lf 819744752043212816))) (node (node (node (lf 11074084997) (lf 100066497462326) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8264961092519480180776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364884) (lf 8855401037858544992332) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121147509)) (node (node (lf 95117487743109) (lf 8855148803294062952464) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702859460773) (lf 7822284272944942678060) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990887) (lf 9076842996352382992396) (lf 1990887) (lf 1990887)) (lf 3293463)) (node (node (lf 117110136283269) (lf 9371864802941729341456) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 127557308317776) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 1400995) (lf 7527136360068471586846) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 8265060179407863906358) (lf 59928820162629) (lf 59928820162629)) (lf 7986913395) (lf 819744752982736926))) (node (node (node (lf 10134560903) (lf 963875879145439267) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 123156577386536) (lf 130303739125925) (lf 130303739125925)) (node (lf 999917328870719638) (lf 136355548954736) (lf 999917328870719638) (lf 999917328870719638)) (lf 1720444884563640382)) (node (node (lf 96217938927759) (lf 6715389541134645952528) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258007) (lf 131952938975276) (lf 65424633258007) (lf 65424633258007)) (node (lf 15906709733) (lf 1212436) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 14429708439) (lf 7084306415907579953182) (lf 14429708439) (lf 14429708439)) (node (lf 680003) (lf 7527091336166825705524) (lf 680003) (lf 680003)) (node (lf 132507057873069) (lf 108864805060676) (lf 132507057873069) (lf 132507057873069)) (lf 3211631)) (node (node (lf 6641602578041397330052) (lf 7896125284738862252062) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793800333) (lf 9372062982216054931510) (lf 121509793800333) (lf 121509793800333)) (lf 7852564533) (lf 1008913530189774888))) (node (node (node (lf 9731907717) (lf 14362001443) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 9372062974519473537064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101305037) (lf 8559919828922833928200) (lf 15101305037) (lf 15101305037)) (lf 16175079617)) (node (node (lf 1225023080250851340) (lf 8855220860888101011472) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8120623145) (lf 7896017207143898185774) (lf 8120623145) (lf 8120623145)) (node (lf 16040927463) (lf 114359276273686) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 10067542152) (lf 8264916051025648255006) (lf 10067542152) (lf 10067542152)) (node (lf 8412670172895966150788) (lf 1116991671688036404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291503) (lf 135253889826896) (lf 69826438291503) (lf 69826438291503)) (lf 3391869)) (node (node (lf 127005875314855) (lf 9150548917749667250206) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750363153) (lf 7896161332227578953792) (lf 53331750363153) (lf 53331750363153)) (lf 69827109511223) (lf 1116987273641295907)))) (node (node (node (node (lf 1597579) (lf 13087703092) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 7527082322370501181480) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929188018558074372242) (lf 1080980466318344264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310323415)) (node (node (lf 5167489035) (lf 1117024659922944112) (lf 5167489035) (lf 5167489035)) (node (lf 8929043885775664726162) (lf 9150395803058917769260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 23623114832) (lf 90169349013516) (lf 23623114832) (lf 23623114832)) (lf 3383707)) (node (node (lf 3556941843) (lf 7822284257551779889168) (lf 3556941843) (lf 3556941843)) (node (lf 1564735) (lf 1008901980485648430) (lf 1564735) (lf 1564735)) (node (lf 136904835899561) (lf 108862791794726) (lf 136904835899561) (lf 136904835899561)) (lf 3457357)) (node (node (lf 15100797073) (lf 8264952079822667284510) (lf 15100797073) (lf 15100797073)) (node (lf 12101424440460528091144) (lf 864791188845625398) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1657386792662138960) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 1008906378532012067) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 864783492264230952) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 9372026965513663807564) (lf 1761367) (lf 1761367)) (lf 16712130805)) (node (node (lf 774698310208405636) (lf 6641584550441164013584) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675319574692) (lf 9371810775139363586092) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1925315) (lf 91268994875406) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 47830836371475) (lf 131951059927056) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325175) (lf 8265105211006091182126) (lf 17114325175) (lf 17114325175)) (node (lf 16040943787) (lf 135253889826896) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 88255274414891845003001860) (lf 8265006123018195828766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 123157516910646) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443662547) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 1144019869408149568) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 8265096200508301541416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798001593970114710) (lf 9150593983432754987092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783935)) (node (node (lf 711647915559436422) (lf 94567664025616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968320663) (lf 8855392013067104190508) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443613413) (lf 9002947938064399990804) (lf 16443613413) (lf 16443613413)) (lf 3309867)) (node (node (lf 100615985488019) (lf 8264898036627138740254) (lf 100615985488019) (lf 100615985488019)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 132507057627309) (lf 134153572876356) (lf 132507057627309) (lf 132507057627309)) (lf 3342703)) (node (node (lf 8412526040113556504708) (lf 9371864810638310735902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 112163071557696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134706483601589) (lf 810742501865848876))) (node (node (node (lf 756683911430455428) (lf 15033983072) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 7527055302971760164908) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510338135) (lf 91268592222216) (lf 6510338135) (lf 6510338135)) (lf 139654084690112)) (node (node (lf 9731956873) (lf 7084360451406527102992) (lf 9731956873) (lf 9731956873)) (node (lf 8120705065) (lf 7084369475098456277038) (lf 8120705065) (lf 8120705065)) (node (lf 16577847527) (lf 135249997512726) (lf 16577847527) (lf 16577847527)) (lf 3375425)) (node (node (lf 19059081228) (lf 6715398556030482104350) (lf 19059081228) (lf 19059081228)) (node (lf 126458200121538) (lf 8265060178308352278580) (lf 126458200121538) (lf 126458200121538)) (node (lf 140203907735783) (lf 135255500439656) (lf 140203907735783) (lf 140203907735783)) (lf 3506557)) (node (node (lf 6715398561535624495238) (lf 9371954882630858309662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132505178579089) (lf 9371900858127027437632) (lf 132505178579089) (lf 132505178579089)) (lf 69826975162455) (lf 864786790262095907))))) (node (node (node (node (node (lf 1106053) (lf 1008901980485435427) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 774711499716657192) (lf 1384489) (lf 1384489)) (node (lf 131956429430928) (lf 9150593972437638709312) (lf 131956429430928) (lf 131956429430928)) (lf 136905775538391)) (node (node (lf 5033287691) (lf 17046683715) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260750) (lf 8855220876281263800364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8523603999) (lf 127552476479496) (lf 8523603999) (lf 8523603999)) (lf 3219847)) (node (node (lf 14026940553) (lf 9371756716550672252944) (lf 14026940553) (lf 14026940553)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 1343524) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 1288081174635470870) (lf 8264925058224903012382) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 44535120453701) (lf 123157382692916) (lf 44535120453701) (lf 44535120453701)) (lf 1144046262788374758) (lf 3506559))) (node (node (node (lf 2483101701) (lf 1008905283517022260) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580068) (lf 8855247895680004816936) (lf 127554691580068) (lf 127554691580068)) (node (lf 1531287650685304852) (lf 117661435084876) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 9372063017957968363702)) (node (node (lf 3020005381) (lf 6641539514444890226704) (lf 3020005381) (lf 3020005381)) (node (lf 7852171301) (lf 7822239236948668891180) (lf 7852171301) (lf 7852171301)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 10182981059645083369476) (lf 9664266256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309039) (lf 9150503890549486485550) (lf 4228309039) (lf 4228309039)) (node (lf 1117020816129425576) (lf 134151559610406) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424599)) (node (node (lf 1335331) (lf 7527091324072197799966) (lf 1335331) (lf 1335331)) (node (lf 15772262603) (lf 8855301946572114755638) (lf 15772262603) (lf 15772262603)) (lf 16175194345) (lf 1008913528579162128))) (node (node (node (lf 2617319431) (lf 1144014371850010678) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 11274879016) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164807) (lf 123159664394326) (lf 135804116164807) (lf 135804116164807)) (lf 25502318700)) (node (node (lf 17043571204107) (lf 92368640737296) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 134149948997646) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 10256777044238822162438) (lf 9371900831738748370960) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 21475369022) (lf 9150593962542034059310) (lf 21475369022) (lf 21475369022)) (node (lf 7584194661) (lf 129757942218856) (lf 7584194661) (lf 7584194661)) (lf 3228003)) (node (node (lf 99517145063557) (lf 10603790366) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871749) (lf 8855392018564662329398) (lf 130305886871749) (lf 130305886871749)) (lf 1108019665060905138) (lf 774711505823563816))) (node (node (node (lf 7305658333200028598407) (lf 963882476215304227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 9150548923247225389096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1810643) (lf 9372026971011221946454) (lf 1810643) (lf 1810643)) (lf 17114800353)) (node (node (lf 1187857) (lf 6641611572038928285712) (lf 1187857) (lf 1187857)) (node (lf 1107989974220062870) (lf 8855446056262632734764) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369543845) (lf 91269531746326) (lf 15369543845) (lf 15369543845)) (lf 3457327)) (node (node (lf 118209782210711) (lf 6641602572536254922782) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377247941) (lf 7896071253637961613364) (lf 125908377247941) (lf 125908377247941)) (node (lf 1067481769849749676) (lf 130855172161606) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 136350046027806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (lf 1117027414004498644) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 819754099167117364) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 9371720700947792756776) (lf 2751782921) (lf 2751782921)) (node (lf 5839151123) (lf 1080976068271767624) (lf 5839151123) (lf 5839151123)) (lf 140204444672183)) (node (node (lf 11476787339) (lf 1117009266760155220) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 7084360466799689891884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14967038111) (lf 114358336749576) (lf 14967038111) (lf 14967038111)) (lf 3318163)) (node (node (lf 12013707411) (lf 100065222246416) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 7527136368864564609070) (lf 1564843) (lf 1564843)) (node (lf 62129453998121) (lf 134151425392676) (lf 62129453998121) (lf 62129453998121)) (lf 3342663)) (node (node (lf 12819095695) (lf 6715425577628246376478) (lf 12819095695) (lf 12819095695)) (node (lf 44535120453641) (lf 8265096207105371308084) (lf 44535120453641) (lf 44535120453641)) (lf 1144045712696983726) (lf 756694357259911184))) (node (node (node (lf 4630683653) (lf 1144013272338382900) (lf 4630683653) (lf 4630683653)) (node (lf 127554691563656) (lf 819747495990444072) (lf 127554691563656) (lf 127554691563656)) (node (lf 134704470204565) (lf 139651667968076) (lf 134704470204565) (lf 134704470204565)) (lf 9372058511608756486326)) (node (node (lf 95117487743115) (lf 7526983229984559317008) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 9371765739143089799212) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 127552744914956) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 12147925125) (lf 7822338300747308433424) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 123156980039726) (lf 8523341871) (lf 8523341871)) (node (lf 7315742795) (lf 114362497499206) (lf 7315742795) (lf 7315742795)) (lf 3473755)) (node (node (lf 417827) (lf 8855256897381701435422) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1008906378532159542) (lf 1679437) (lf 1679437)) (lf 16175177937) (lf 774708756708950046))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (node (lf 1351104630041640972) (lf 9150503887250951602216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122609976533143) (lf 131956428636256) (lf 122609976533143) (lf 122609976533143)) (lf 25502318700)) (node (node (lf 9961448974183116652550) (lf 9371702673355143708688) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7986405415) (lf 116559775957036) (lf 7986405415) (lf 7986405415)) (node (lf 7315693637) (lf 127552879132686) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 14429642899) (lf 6420223629252828135454) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 9372062977818008420398) (lf 565315) (lf 565315)) (node (lf 7315497005) (lf 134156257230956) (lf 7315497005) (lf 7315497005)) (lf 3178861)) (node (node (lf 125906229502117) (lf 1116979577060130846) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301325) (lf 9150593966940080570422) (lf 121510062301325) (lf 121510062301325)) (lf 8121131093) (lf 810740296400142376))) (node (node (node (lf 9731907719) (lf 1080976068271767587) (lf 9731907719) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 9371954888128416448552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728715) (lf 7231754255613330292744) (lf 1728715) (lf 1728715)) (lf 16712081633)) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120623157) (lf 9372062976718496792620) (lf 8120623157) (lf 8120623157)) (node (lf 7449927719) (lf 135249997512726) (lf 7449927719) (lf 7449927719)) (lf 3211577)) (node (node (lf 10134659209) (lf 94568603549726) (lf 10134659209) (lf 10134659209)) (node (lf 954875284410613892) (lf 9371810779537410097204) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574823) (lf 129756331606096) (lf 69826572574823) (lf 69826572574823)) (lf 3187075)) (node (node (lf 96218610196615) (lf 9371900839435329765406) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750395921) (lf 131954281152576) (lf 53331750395921) (lf 53331750395921)) (lf 1117027413064843444) (lf 1008900880973791267)))) (node (node (node (node (lf 1597575) (lf 918833290969448500) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 8264925063722461151272) (lf 7046766629) (lf 7046766629)) (node (lf 16309215443) (lf 16107044936) (lf 16309215443) (lf 16309215443)) (lf 140204310421719)) (node (node (lf 1155085) (lf 1080987068958376032) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 193520556818512) (lf 135249057988616) (lf 193520556818512) (lf 193520556818512)) (lf 3482023)) (node (node (lf 14161436819) (lf 9371765723749927010320) (lf 14161436819) (lf 14161436819)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 132506789404841) (lf 1359910) (lf 132506789404841) (lf 132506789404841)) (lf 3244363)) (node (node (lf 1581215) (lf 98966650126366) (lf 1581215) (lf 1581215)) (node (lf 57729259970569) (lf 9150593965840568942644) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 864780748316999696))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8855256902879259574312) (lf 11745468587) (lf 11745468587)) (node (lf 1098995421161226388) (lf 9150548943038434689100) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147497)) (node (node (lf 112709673787525) (lf 9150296708473952649232) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460757) (lf 7896071249239915102252) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892547) (lf 81373390077966) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 954862087049461892) (lf 116557896908816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 8265096203806836424750) (lf 17114341567) (lf 17114341567)) (node (lf 15906726091) (lf 129756331606096) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 1466531) (lf 105563719991326) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 9150503894947532996662) (lf 44535388872717) (lf 44535388872717)) (lf 7986896947) (lf 864780749256523806))) (node (node (node (lf 11208302727) (lf 1008911880586788928) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 131952670539816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 139654083887216) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720444884563509310)) (node (node (lf 96217938911371) (lf 7084324422609508073488) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3260711)) (node (node (lf 12282159239) (lf 756691603649003550) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 130307900154029) (lf 114362363281476) (lf 130307900154029) (lf 130307900154029)) (lf 3244399)) (node (node (lf 8412526040113757855906) (lf 8265060166213724373022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886822541) (lf 12885491776) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461) (lf 1080956280485314600))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594819598) (lf 6641611587432091074604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832804045) (lf 78074452492296) (lf 14832804045) (lf 14832804045)) (lf 139654621692128)) (node (node (lf 1225023080250851336) (lf 9150368766067990708240) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362510377) (lf 8264952088618760306734) (lf 4362510377) (lf 4362510377)) (node (lf 16577798375) (lf 127553416003606) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 19059081228) (lf 8855211861385427648542) (lf 19059081228) (lf 19059081228)) (node (lf 1630279) (lf 1144013269854912564) (lf 1630279) (lf 1630279)) (node (lf 13503521126143666995246) (lf 129757942218856) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3416479)) (node (node (lf 100617059360903) (lf 9371909846634584522782) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843385361) (lf 8265096213702441074752) (lf 62127843385361) (lf 62127843385361)) (lf 66528440148023) (lf 1116987276527599660)))) (node (node (node (node (lf 1335443) (lf 954862087988478004) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1744981) (lf 1144030862041055304) (lf 1744981) (lf 1744981)) (lf 140204310323383)) (node (node (lf 1140957189) (lf 1144046257687216240) (lf 1140957189) (lf 1140957189)) (node (lf 1482805) (lf 9371756731943835041836) (lf 1482805) (lf 1482805)) (node (lf 1843423) (lf 91268860657676) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 5704425491) (lf 8855301925681393827856) (lf 5704425491) (lf 5704425491)) (node (lf 4362592311) (lf 1080959575597318190) (lf 4362592311) (lf 4362592311)) (node (lf 136905372803241) (lf 114360350015526) (lf 136905372803241) (lf 136905372803241)) (lf 3490125)) (node (node (lf 1581201) (lf 8855247890182446678046) (lf 1581201) (lf 1581201)) (node (lf 12101532530700077023240) (lf 7527136373262611120182) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1657386792527921232) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 1008906383028650038) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 105564391079976) (lf 15772016811) (lf 15772016811)) (node (lf 65426781003847) (lf 123159530176596) (lf 65426781003847) (lf 65426781003847)) (lf 136905775554793)) (node (node (lf 918813498284261508) (lf 6715371526736136437776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319574676) (lf 918828887084433452) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925283) (lf 91268994875406) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 30238650327047) (lf 136349106503696) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819226783) (lf 8855401021365870575662) (lf 12819226783) (lf 12819226783)) (node (lf 1071986469458493610) (lf 1900648) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3514795)) (node (node (lf 88255274414894044026257412) (lf 8855301933377975222302) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12248998395249496195084) (lf 131953610063926) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16443662515) (lf 1008913529518686238))) (node (node (node (lf 13355835527) (lf 589891) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 8855392010868080934952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 778323) (lf 8855446079352376918102) (lf 778323) (lf 778323)) (lf 17114718431)) (node (node (lf 783705509597364358) (lf 7822194185559232315408) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 855784546461073558) (lf 9150539918246993887276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15906676933) (lf 127553281785876) (lf 15906676933) (lf 15906676933)) (lf 3326251)) (node (node (lf 118208171532435) (lf 8855193846986918133790) (lf 118208171532435) (lf 118208171532435)) (node (lf 1613893) (lf 864790089333997620) (lf 1613893) (lf 1613893)) (node (lf 130307497500845) (lf 135253084520516) (lf 130307497500845) (lf 130307497500845)) (lf 3408241)) (node (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 7822338327135587500096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905641205973) (lf 819749701120606252))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 8523620447) (lf 107761266884616) (lf 8523620447) (lf 8523620447)) (lf 136355549806784)) (node (node (lf 114908697059465) (lf 98965710602256) (lf 114908697059465) (lf 114908697059465)) (node (lf 1405189058061565992) (lf 819750794525327406) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 1302559) (lf 7527055295275178770462) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 8855355988668131672116) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507192058031) (lf 134156257230956) (lf 132507192058031) (lf 132507192058031)) (lf 3539325)) (node (node (lf 8486322024707362447522) (lf 9150666011339979096094) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 132506252353681) (lf 8265105220901695832128) (lf 132506252353681) (lf 132506252353681)) (lf 69826975031351) (lf 864786796906020910))))) (node (node (node (node (node (lf 1138821) (lf 1008913530592428078) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 7527046293573482151976) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898653840) (lf 9372026958916594040896) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 136905775538359)) (node (node (lf 9597722763) (lf 963886879429279828) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 9150368781461153497132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101321431) (lf 130851011411976) (lf 15101321431) (lf 15101321431)) (lf 3227907)) (node (node (lf 936828446616682632) (lf 7084369458605781860368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548467) (lf 8855256906177794457646) (lf 1548467) (lf 1548467)) (node (lf 1908841) (lf 127554355527716) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 1288081174635470862) (lf 8855220868584682405918) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259987013) (lf 131953475846196) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317913796782) (lf 98966985793588))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 9150395800859894513704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704470319301) (lf 123158993305676) (lf 134704470319301) (lf 134704470319301)) (lf 9372063017957968232630)) (node (node (lf 5167489029) (lf 6715326490739862650896) (lf 5167489029) (lf 5167489029)) (node (lf 7852171285) (lf 7896026213243641315372) (lf 7852171285) (lf 7852171285)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 12147925139) (lf 1080943082922901520) (lf 12147925139) (lf 12147925139)) (node (lf 4228309023) (lf 9371864819434403758126) (lf 4228309023) (lf 4228309023)) (node (lf 1117024664621465768) (lf 135251071254566) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490135)) (node (node (lf 303139) (lf 100066161770526) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 9150449851752004452406) (lf 13758980235) (lf 13758980235)) (lf 132507192074449) (lf 1080953530431176720))) (node (node (node (lf 4764803079) (lf 105564055601216) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 1116985074618269736) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211661586583) (lf 131955757547606) (lf 118211661586583) (lf 118211661586583)) (lf 25502318700)) (node (node (lf 17043571204103) (lf 7822176171160722800656) (lf 17043571204103) (lf 17043571204103)) (node (lf 3691405351) (lf 8855355984270085161004) (lf 3691405351) (lf 3691405351)) (node (lf 7047258181) (lf 108861181181966) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 10256777044239291965446) (lf 9372026932528314974224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581247) (lf 9371954891426951331886) (lf 1581247) (lf 1581247)) (node (lf 7584194637) (lf 130857453863016) (lf 7584194637) (lf 7584194637)) (lf 3260771)) (node (node (lf 125906229469349) (lf 954849988058873886) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 783718705078321192))) (node (node (node (lf 1122313) (lf 963882476215304259) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9371909852132142661672) (lf 1433647) (lf 1433647)) (node (lf 1810635) (lf 9372026976508780085344) (lf 1810635) (lf 1810635)) (lf 17114800321)) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 9150593961442522431532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041038983332) (lf 91269531746326) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277107)) (node (node (lf 118209782145159) (lf 6715389548831227346974) (lf 118209782145159) (lf 118209782145159)) (node (lf 117111747289221) (lf 8265006135112823734324) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080994217999302828) (lf 134153707094086) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3342711)) (node (node (lf 88859811120682653817520134) (lf 139648580960286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843418185) (lf 116561118134336) (lf 62127843418185) (lf 62127843418185)) (lf 1117027414004498612) (lf 954870334929666092)))) (node (node (node (node (lf 1138823) (lf 864790088797028387) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 6641611585233067819048) (lf 7046766631) (lf 7046766631)) (node (lf 14430150867) (lf 14227767368) (lf 14430150867) (lf 14430150867)) (lf 136905775440087)) (node (node (lf 13624270987) (lf 1008923977362178134) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 17114587295) (lf 9076734907762302648328) (lf 17114587295) (lf 17114587295)) (lf 3326211)) (node (node (lf 14161191059) (lf 7822239221555506102288) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 66527500509225) (lf 135250937036836) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 14966579343) (lf 7084360459103108497438) (lf 14966579343) (lf 14966579343)) (node (lf 57729259986953) (lf 8265105214304626065460) (lf 57729259986953) (lf 57729259986953)) (lf 1974385) (lf 774698303698001936))) (node (node (node (lf 9463472261) (lf 864791188308672547) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 7527091329569755938856) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 8265096220299510841420) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2039929)) (node (node (lf 112709673787531) (lf 86871082516496) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 7527136367765052981292) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131)) (lf 3211543)) (node (node (lf 14295408773) (lf 8855355968876922372112) (lf 14295408773) (lf 14295408773)) (node (lf 8523341855) (lf 131953073193006) (lf 8523341855) (lf 8523341855)) (node (lf 7315742763) (lf 1622086) (lf 7315742763) (lf 7315742763)) (lf 3490139)) (node (node (lf 1351843) (lf 9150404802561591132190) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 1116992771199664182) (lf 42336231399437) (lf 42336231399437)) (lf 16175145169) (lf 810734797835231262))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 1351139264859291660) (lf 116559507521576) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116066455) (lf 136354475212896) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 96216999387275) (lf 6420241635954756255760) (lf 96216999387275) (lf 96216999387275)) (node (lf 7986405399) (lf 117659287601196) (lf 7986405399) (lf 7986405399)) (node (lf 7852564517) (lf 129751902421006) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 10671546503) (lf 6641584558137745408030) (lf 10671546503) (lf 10671546503)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 110016382146554406048989228) (lf 135255768875116) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244397)) (node (node (lf 125905692565637) (lf 1144001175227007006) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 9371954895824997842998) (lf 130306155323533) (lf 130306155323533)) (lf 8121131061) (lf 11275624488))) (node (node (node (lf 92918464454791) (lf 14227767331) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594852390) (lf 9150666016837537234984) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 122060556353738) (lf 7305541231908302716936) (lf 122060556353738) (lf 122060556353738)) (lf 16712081601)) (node (node (lf 1224988445433233416) (lf 7822203192758487072784) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362526761) (lf 6715425586424339398702) (lf 4362526761) (lf 4362526761)) (node (lf 7986798631) (lf 107762206408726) (lf 7986798631) (lf 7986798631)) (lf 3277113)) (node (node (lf 1237129) (lf 7822194193255813709854) (lf 1237129) (lf 1237129)) (node (lf 1026932878448541828) (lf 12080185396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574767) (lf 130855843250256) (lf 69826572574767) (lf 69826572574767)) (lf 3219847)) (node (node (lf 127005338443943) (lf 8265105202209998159902) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843418129) (lf 136352327729216) (lf 62127843418129) (lf 62127843418129)) (lf 2023543) (lf 1008900885470511148)))) (node (node (node (node (lf 1204363) (lf 12080930868) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 9150368779262130241576) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 16643981384) (lf 14430134419) (lf 14430134419)) (lf 140204310421687)) (node (node (lf 1140957195) (lf 1117015865977405536) (lf 1140957195) (lf 1140957195)) (node (lf 16308953267) (lf 8264952087519248678956) (lf 16308953267) (lf 16308953267)) (node (lf 23623114846) (lf 78074720927756) (lf 23623114846) (lf 23623114846)) (lf 3514795)) (node (node (lf 945853788350218387) (lf 7527136352371890192400) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12685058221) (lf 9371810776238875213870) (lf 12685058221) (lf 12685058221)) (node (lf 136904835915945) (lf 127554489745446) (lf 136904835915945) (lf 136904835915945)) (lf 3293515)) (node (node (lf 1843359) (lf 7822230222052832739358) (lf 1843359) (lf 1843359)) (node (lf 57729796874249) (lf 9371954894725486215220) (lf 57729796874249) (lf 57729796874249)) (lf 62129722695761) (lf 79169669324816))) (node (node (node (lf 10000375941) (lf 954863187500105782) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 9150404808059149271080) (lf 11611234443) (lf 11611234443)) (node (lf 9003002017000365523092) (lf 9371909871923351961676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131113)) (node (node (lf 112711552868493) (lf 9371657637358869921808) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892515) (lf 82472901722126) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 9150539919346505515054) (lf 12819292335) (lf 12819292335)) (node (lf 15906726059) (lf 130855843250256) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 1351717) (lf 7822284265248361283614) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (lf 7718199347) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 136350717116456) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108003719927611542) (lf 139654620758136) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720444884026638398)) (node (node (lf 96217938911367) (lf 774698305577123856) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 139649520484396) (lf 135801968418967) (lf 135801968418967)) (node (lf 15638241477) (lf 108861583835156) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 14429642887) (lf 7527028273677414498334) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 7822239241346715402292) (lf 1630403) (lf 1630403)) (node (lf 132507057823949) (lf 127556503011396) (lf 132507057823949) (lf 132507057823949)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 8855355976573503766558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898132676) (lf 1116998268757803072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905641320661) (lf 783720896249823267))) (node (node (node (lf 11342520453) (lf 15033172003) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 6715398563727063498796) (lf 96218744414351) (lf 96218744414351)) (node (lf 123160135106764) (lf 90169080578056) (lf 123160135106764) (lf 123160135106764)) (lf 139654621692096)) (node (node (lf 1225023080250834952) (lf 9371729694952907980816) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8120705077) (lf 9150395804158429397038) (lf 8120705077) (lf 8120705077)) (node (lf 15638257863) (lf 129752439291926) (lf 15638257863) (lf 15638257863)) (lf 3522875)) (node (node (lf 2326548) (lf 9150359766565317345310) (lf 2326548) (lf 2326548)) (node (lf 12027736550504384708614) (lf 112162266251316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203907735787) (lf 130857453863016) (lf 140203907735787) (lf 140203907735787)) (lf 3441021)) (node (node (lf 127005875364007) (lf 8855446048566051340318) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 8855392024062220468288) (lf 62128917192721) (lf 62128917192721)) (lf 69826975260759) (lf 1144008871808172067)))) (node (node (node (node (lf 1597587) (lf 954870335466537012) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 7822230227550390878248) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 1008923970718318664) (lf 64327135043605) (lf 64327135043605)) (lf 140204310192311)) (node (node (lf 3020038157) (lf 1144050655733727352) (lf 3020038157) (lf 3020038157)) (node (lf 3557187621) (lf 7084369473998944649260) (lf 3557187621) (lf 3557187621)) (node (lf 1843421) (lf 114358605185036) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 3556941829) (lf 9150449830861283524624) (lf 3556941829) (lf 3556941829)) (node (lf 4362592303) (lf 112161863598126) (lf 4362592303) (lf 4362592303)) (node (lf 1117024664621465828) (lf 8560226090190170095654) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391829)) (node (node (lf 1843345) (lf 9150395795362336374814) (lf 1843345) (lf 1843345)) (node (lf 12101532530700077006856) (lf 105565330604086) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 132507192107241) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 1008913531129298998) (lf 13221666949) (lf 13221666949)) (node (lf 15771984011) (lf 8265006128515753967656) (lf 15771984011) (lf 15771984011)) (node (lf 65426781003799) (lf 131955623329876) (lf 65426781003799) (lf 65426781003799)) (lf 16712130793)) (node (node (lf 918828891648401546) (lf 7084306408210998558736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098977826827436180) (lf 11543314476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990851) (lf 114358739402766) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 47830836371463) (lf 139647641436176) (lf 47830836371463) (lf 47830836371463)) (node (lf 17114325167) (lf 9150548926545760272430) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 1933420) (lf 1941613) (lf 1941613)) (lf 3539297)) (node (node (lf 99517413531813) (lf 9150449838557864919070) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386380) (lf 136351656640566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16577880275) (lf 1080953531370700830))) (node (node (node (lf 11208417415) (lf 1597512) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 9150539916047970631720) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778315) (lf 9150593984532266614870) (lf 778315) (lf 778315)) (lf 17114718399)) (node (node (lf 783713206245908618) (lf 8855211853688846254096) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974220161190) (lf 9371900847131911159852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906676901) (lf 134150351650836) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 118209782145171) (lf 9150341752166807830558) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994218402152652) (lf 114362497499206) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3457393)) (node (node (lf 30239724216359) (lf 117658348077086) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 7896125303430559924288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641205941) (lf 864785697394393132))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 7822203208151649861676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510338079) (lf 108860778528776) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 9731940489) (lf 7822230214356251344912) (lf 9731940489) (lf 9731940489)) (node (lf 1405189058732654632) (lf 100067235512366) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 52228882882575) (lf 95668115193886) (lf 52228882882575) (lf 52228882882575)) (node (lf 126457193447558) (lf 9150503893848021368884) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203907735727) (lf 135256305746036) (lf 140203907735727) (lf 140203907735727)) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 9372026940224896368670) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131956429430988) (lf 8855401031261475225664) (lf 131956429430988) (lf 131956429430988)) (lf 113039213253971786519461942) (lf 95662343831587))))))
set_option maxRecDepth 524288 in
private def p29883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1142132c1490041097e12f830904c93b6e2808e1a9db3015c70d4ed780ae3b5627e8e1a9d6313747584741866e1d0236cc6f90db13ad61078eb49da70e9c1ee4ecd89f63b32705c48b1c7d1b4e10786d285b706c416d8e0a9da3108439b871f8eea1c7a767c5bb08de044c20d410f821e11ba0f2c1a904d607920f3c1a903cd3ad60d484e91d693b3632c86228407017c0d882db04053b2e26d8df28b0b14cc32c85849bf3018c6fc4ec98a66157a3b7c44b0edd3b1e23a84329c8f11f472347558eca1d52762c01701c51d6e2ba86d90df21d6a378c7810de20c0a74ac4f71d293b0e2dc86229d8312e42c34def836237ba21cc61305c510d621a846508713afe309845686e30d541b84ebd8952161a75dc46d08d6114275cc30f04fd3ade27c821f1d593ad616581e69d630d547584eb38a56153a758c03b07aa0dba1e9c3d3078e11ba3b7c44508dd180e30184c285b30b5416c83108e871dbc3a184a4840306c41004eaf89ee3ab626b85249ccf067c5364045835201142778e669d5714cc2c3445988b2157a300cdbf0d8117fe11e83108947180425185fe9d3b00fc0b946d3859618dc15386d31d393aa625c858c9d4f158422cc4b90bc9115e22b846908b138360318e0c9d4b103c22a4ea38b721384261458986aa16221c0c0371ce50b96280805707010b8e171830b05c913260d384c89d43179414985669d3b06a474e4e9f8b0e198c2c646a18eca1a8274ec4e9009a079a1bdc35706f51b5636a86b18eae1ac21bfc05d06fd0b0e0e28133057f0b0c18382be9d37195474ccd9d030937be0318dee9d2f054c24684549d2b135c28f4e93835e00e40e945ed864217a623f86c28acf17b425585e88ac7159c25485628147028c727854d049e1de436fc7610dbd3a4627281da9d1f021c05d4e8d8b72179a745c5b909c2179a744c58d0b613a1e19b82dc9d0b39fc6b54e8387ee0fbc6134e8189ba378a73fc6371ae118ae04380d88c4f189c259862a9a6f34d469b85911a6539f60d882038a06080a73dc3331c0139e606e8237010e098a37bc3030e0a1bda73bc4fb0cb2189273ac25d04ca08dc05e4e73810e02f2738c4110b8939be04380da9cdb18c46994e6b9c8234f2734c1b3046e0082733c2cd03cd399600984c29cc718dc6bf4e61851e0c4272fc1b109fe130a72ec0511ca5396e2e785cd11fd38de0088e369cb308d413f4e5787ee231272ac4210eee1c863b587208c6334e43188d3a8ee713cc29046918ee61a443b4c737092d1a4e349876886c30d341b046eb8b0e08d418845bb8b7611ba264c2a3099200ac0dd46d385fa1b4c3b686ea9ca708d404680d88183054c2468190817f02fc00380c08d871b0c24b4e51863e0d12727c54d0c95393623d872589321b0e1a2873b0e7a1c02221c4430e4a1b0a725c03f06d91a1620b801f00221154229850106fd1a0e00186850d05392629c83aa870701841c14e478932391632b8e438efe1cd21c1c357089e14041c14e418c6a350a71fc33f0cc138f626b836a8d5b136410e85228d1b1a34356442b884e10ac2374e3b8926068a71cc2ad0c8538de00b80da9c6b0a5c1884e3388ea0f72718c28f05bd38be6b586351ae538b636686ec9c570d0c0d146ef8eae1bba714c355035e01040104e27881e11ba712c2ad05660c42711c31303453886272804106dd1b363b786cc9c3f13dc70d4e1d821a0c426f3c08f01b51afe6f386be86fb0d5c1be4e1b86ae0dfa70cc0e50345385e15684e30b7a17aa70ac1c1004138361ab8e0c9c2711fc5684e079c0e1afa708c56905091a6e34d86be9c1f080c27f85030cc13836282837e9c17140c1004e098362080a703c7810e693816094812f0041380e25c85e69c0308d41424dff88ea10c26fec357070537ee6f484989bf30d5c28283829bef06c428282029beb103c21b44cd898e1332355c7570d551d3e3b2874e9be716e42f24df188e60f62384c76f0e1137be28282009bdb36fc39b469b8d3637ae39a84989bd336ac39b4de78f021dc2393c73d0e4d1c9634987249bcb0c546e644cd899a167235bc7370d221adc0bb474b8e121dbc3a54d99894a36643a64de38a6615826f0c2350501377e27a851e9bbb08d42ae81c304b914a625386248a4f149c25385289bb712cc25c85849bb3129c25485849baf1a5c3bd4dd5812a14fc6e6475f89f618922cccdb10a921de42cc86958d2a1d7a6e9c77f0ee137466d58dc49b9f06cc0da83109b9b08d41304dcb874e11ba6e4c05100f6001c06d4dc780b2036a6e2c5cf0c91370e34a86a501e5370637e8dbf8eea1ada6dec1bf062e096a6ddc35906b611ba6dcc40b088536de05c81cb04c536d608c85c7086536ce2a4824e9b6315243254741851e1c0e11a83170621162e6d586fc8b1313841b840e18b1212c42c540df81be003c07046998d321c0a340c6810e821292372c7610dc91b863c086e09b5f103c2194dad8b32192c3ae8dab8eea1dca6d4c05101b5369e19083451b4b061c6d1c6fb1b431e0435f4d9f830e36763c286c78e7a1b1a3bfc7810efd366e18b825c9b331db43a04d97868a36563bf87810df5364e23f89e49b230c7c35dc345013e1c040bc86978d2e1aea6c7c09f1b1b05e46c5c0f31b131adc3ba86a29b0f361c56480a111c1361e04f80a91261361623f8d83864206126c0c3a507ad) (ReplayFast.packedGroup 6 0x40260548178a00f07ac1155005826205ca2abc5510aae130a801c53908dd40060d981b104fd058e0ae816300413ffe23e86f49ffb0adc7ed4ffb84760a127fcc47d0e363fde72184968e370ca438d4ff59fce3fce6f684969fe33f9c7f7cded09311a9e353873e9fdb11b423584549fd7061c7f4ce07092d3f9e04f81789fcb11f423f89c09fc710141ed4fe18a6a0eaa7dfc0791f7d3f7e75082b89f130c2418281ed1f1117ae26d8561097217aa7eec05d08b53f6e27181da9f8f07b4111428783e2088a141c287061a0a0a5d7c1eb05c52dce30f8fc696a32ebc5b982f116a12ebe17b82e9175d3f660f58fd79dbe0a027eacdab1ed13f4e6ca86549fa31b841364fcf8a0607f2051c23101453f3620b81169f97016c0fd4fc98ade3f127e3c15905c13f1619784850cad3dee08c8f7a9f8716fc20d4e11818638420eac4df03a905ee6eb817a9f830c24182830703d60a0432c82de8e3711f438d4fbf8a3a08b27dec4890cc13eee0fa8e869f731a2c2524fb78ab2154c2614f8789023e1a7dac5c70c913ece19186549f631df47b44faf8baa19227d6c1bf05220ae27d1c0b31f453eae11a833f05093ea639d82e29f4f06fc15c4fa58ade195a7d1c0ad00413e860df82229f3f0a3c15e4f9d88d60f722c5c58b0c913e6e26e83708e271c4c3bd4f998bde04dc1714f97890a3d827cac4330df311b41ee43bb8df20eea7c9c13108653e46270836e9f1f15fc19f828100b60a127c6c413022d3e2e1048d169f13034413f47238d7a1c8a7c3c5f10ca93e1612d8f8389be0762322cde90c893e0629f864a9eff06fc15d4f7d881e114a7bdc5c705793de602d80209eef1c7424a4d9f865e367c32a4f758a020dea7b9cdd10f053dc622e84209edf0c3c12e4f6d881e10ba7b5c09502f53da62e686489ecf374c3244f6586660a127b1c5fd0ca93d86194871b8be619521dec3bd0e361ae2393c7270f093d7e2808ed88df31be43bd4f5d89c607521dfc7790e360efa7adc03f0e8d3d6626d85e71eaf12e42af4f55826e17bc1704f5383d609fa7a8c4d903a93d3e030837c9e9b13647a5c03303ad3cb626b85229c5b3cb41528e2c821b043414d4d0f80b6343a762c0591d8a05a27a4c05d1da93896003808d1c4a076239dc05b0e753b062598ec09e8f00e40eb4f458df60d1279cc4e51e713d0e2de829a9e2313940208f109e8300f427182b703b13cfe01d836c9e7b1394020837286b3022c1ac4f3b8a76090279cc04106e13cde00383aa9e6b0944188476b807e1daa789c21d1e253cce07c8e8e9e5b0a947964f3189aa190428f4f2f80c2387a796c4cf03753cae09882bc9e530e9429e4f27851e0b82716ce2d05f91d2e28281fe8d3f19fc055c69f015514461b0874b0a213c9601682a303753c8e27181d89e430a3c19b82e09e3f118c22a4f1d894e386a78dc3171b993c660a681169e2f13640eb4f158546132471682fe9d9713cc7654f1389f21364788c20103fe07643a081d69e1f13940ec4f0d89ca075a0e9c03303a53c2e02b8e1e9e13015c03d43e1894210121edc3db08ce0f82783c55b0b61343e13e84ff1c111cee13e873a99c3343c6704f058c5a3c0e20c85c1022d3c0624b86f50e6d3bfe14782b89dfb140c0ff4efb81922caa77cc23d0985139e31d85a109cd3bde258855e9deb14ec779c0890481167e27984d30b3e1482778c4d30a413bbe1fb8c469ddb0cec1884eb5809a3ad2775c7150d693ba623884309dcf16e431d8ecc9dcb11cc1eb46ef8256045a350c6ef0005033635080cc9dc700d4767c4d706dd343e2208d0e9d97169428f4ea3843e015403d4e0f91fa24f417b891899c706c427f820100420a5408b46a18d421a1a3c0c4750eeb10c423683d88edb01fc341476b885a16223b2c05706f91cc602b87308ec3123c0c8475b874e024a3abc2cb059a338a3a4c4fd1bf91d1e26e836e8e8b36ac6d8473d9a0e083c67e473b89fe07fa355c6ab00051cce295875a8e6313dc6fe472f9b763b3a396c1b11c1d1cae1aa8ea2837b069c0de41bb834e06ea1b1c34d06c507a60d481e886ef0d3c1bb47058c763b2a364c7050d911af638286bc8d4f1c1435347138e7a1c4a38ec73d0e751be639e871c8d131be4344468f8df21a3a373c7330dcd1a2e399868a8d671ccc359471b8ec21c6a388c7610e211a963b086a48e1f1dac38746f58eea1bd236ec7750db91c563c087148db71d5c36d46f38eca1bca374c76d0dd119fe3b6867e894b1d2425247298e8e129238cc7450949118639884608e2f1cb423047158e521182389c72f08c11bd6395846087471c641d146f38e2a0e8a374c71307451b9e38b83a286071bd418146dd8de60c0a146c6e905191b6e373828c84671b6c11946898dba08ca001c68900051a1e34380028cff19fc001468b8d16000a347c68f00053a9e26d8ea69dc312e42b04e9189fa0dea172c35705c90dfe1ab837e9c9306bc748435986b23922264c2150991392e1aa8e4a9c7b0d5471e46ad89f21ab2120c1b3048107fe0d881fe83fb06c40fe43ab86b20eaa0edc1af03b507660d781d883ab06bc0ea41d7835e075a0fdc1b103f50db61aa836c86e70d541b9429b836a0a6a20dc35b0835074e0d781d286df0d541b7436b86aa0daa16dc05f05b537de0318df69c430d547104edf861e0c3416f4edd881e)) (q (ReplayFast.packedGroup 6 0x431c13790ab0cfa0d1431d86fd1b7e41b415f81bf21e109be344856904de3864147903f02a207743b080c3165a41a618f827520d23942137d0c722b21a242b48bbb04de1aec54142c78dfa0d12137d14715a21ad411886e10de20b1c137515b862e0c4415c81cb1cd145560e691218bbe0afa344c68922b20a3c5b9909922160d1437e91071b7e4542883c6fb0dfa36846df9154a1330a3c855903f02a2187430b81dd03621d8488380c3165a2b1618f8fd11ca21bec37e86e11b7e36ac7bd909904da05dc324864b06122b1408c85c70a7e3ca415f81c72241456634480e5225e38628abcf7b0df944be18b828f225d370e6e186c4a2ab454c8988fe715c1454e7f38972a2a33f9c541514f9fce2aa28a6d0c722970d1437e8dbf228d45260a48f8ca28f3f9c568514585720afc81e85c70c8d450e0df82248ea3256c8988a628d13198c5dd82f1189d14be29786890ea2153a8a0c6fd0df63dec89fc28b0de144f61958186a2770a443815139a25205da89bc3410e060a44855867d0c7644d470090e981ae43a289ac1cb025a0afa899c0c90656120c8728186a2630324195909ca20f40fc0a8910703fd44be19d903f02a20c443b08237225b016c06e512ba06e44a66eb8648a24f1b7c35c5115a24e4454535512785f60bbc5e651259b7e0c5c87d5123839639ca890c7ef098608c4403511f862e15640e68262a23b3dec360511b80be07fa7e8c31f1ca208c47e886faa233179415e5117a1022f3288ac2f11465444e18782809b8337041a251119b423d12887c2bf221b3c3421a46478a7e191a885c31f06422612884c317061e0aac12d472d84061cb4883c05b0ec144163068317218e0d1437e91039b5636fc880cf8121f53af62538ebca1ff343c396805f032143f683c8a8295cb2b945a1831f04623944834826ea1f743dc87cc30f1ef543de84f8260a1eb0a3c7bd50f3845e0c42878cbbb05de294a2c5c58b1ca143be17889aaa1db0c3c1848ef8a1d70c3c18482baa1d3035401050e7895e12b4187830904760af415d803d024e0082872d07f0d81438e14985c4a1c30a4c86fc2bb057a00f40eb47f1863a0d123f7c7ef0fe2130a44ad0470345224e4498895098543763259095a12a1df20bacdbf02e9382e3058e0aa1b70a4401050d9839a0972168c3170e06373c14984c2830309b41688180a1af408c7f350d58a9a192c3bd869720110b062e382c0a14f187485350d38502432c14250d1874a0e9c12050cf867e187430b8ef99b9e3be418850cd86420c744d550c7863e431a865c05b040143260df8226a18f0c7458250c585260c42861c0c9030d43065a280c913f142fe25584a70c5141c683882c08d9f1d3c36750bd8622373c11c84c2a177017c39650b9965a03244f050b7846e037285acdbf02f116fe2df84c2a16701443b050b180aa07ea857c08d048142b67f38ae4a157123c1a08660a153160c26150a78c2e130a852c2391e51428e32481192143171c21a509f812a05e284ec483030d426e1908186a13336fc81b50978b023ca284ac6990689424e19c8310a12306fc81e82b8a11f08e429e508d8282422e2418184a11311b41eb5087823210d2842c5470c95420e0988434a1030c7435d507f9b7e3f9a83ecfe715d141ee147815105c141e66d890779bae3f9a83acdab0c9541ce261861103ee0b7a838c30f04c541be1558262a0db04640bb46118c0e1844261506b80ce03da834c6e10df5419e0df822ca0cb0c5c0e69063846a09727d2c5790afa130a273c63f09cd36e61968fa4899f11ec6dc41bb899e06ea830c4d71d952dce19d8b72850f01c41434d9f890a367a7bfc3171efd0a360d6828c8db706b436d4233835608ca344c1ab0d111bce1a886f287470d441d146e786a21b9a374c3510dd1414e24290529ec70ca47b14f2d89ee3cb2731c6351cc540d626f90349e1b01047864f4d84423d32724c0411c91417e1978da10efe121482981850bde04dc22a505d867e160c0f78de0a0b70fac24c505983e2014411350578efa415634c8e50a0a70cbc32a4f7b9b7e36ac0bb8f7b0c9141460f58e869ec712047b1504f8c0e18442ab504d890a36843bf8185059e1952825c47d092d41262f08432a08f0ce4147815105c2183433e504588f6125a221c4430309410e186830504b93ea624783410cc205447d487608d5701fc01486aaa083125c721ce430ca93d4e19b8f529f2717847c9503f82a20ce416e503d861e0c1c0df825c9ef30a0414280871ef13dbe18b8f6f057540ee18b81bf1ede3dfa81cc30d060a156c1305037814205e2301c6090c051d861a08760a06b00e412c81da87a30f141e8846e870303e41c0418d831a0cfc06f445989b611620ddc2a9037540ce0028e1aa063124c33d502f82de1152732c0151cc93c9607c8e6e89a313447924361898e0d826fdcdfb0c9540ae01c902aa05b187c173502b89be09640eb502989ea3ab2813c02f00f54096242818681c7016c071474b80c61d2a811c6bd0efa192a355c6ab0249405626e8035202940860ac861305c1407e49180a911ad407646180a91171406e0ac81729c07380c2b04ffd807a3ff234ec0a9119d01ae34e806a8b0b168427d8584a03314cc72f50178396096a80ac3c906dd404e2698522a02312c42b2500f88fe3faa806c1f10455402e0f681ef1bf9) (ReplayFast.packedGroup 6 0x22648c04c7580a642ca403c77d0c991d463bf8f6283ff05bc11141fda31e321c3a8819503f903b663a8c9701da32fa0fec317216207f4147916d05c2294c28181ff00b600540d8917f100e462c29085af217231d465f8311042603b465c8251192d462e18b91a0a2ff0a3c18b90c9232545b6147831700be05ac0a581ff057212d40e58e6906213f2e360818483fb07f47e584f914a6201e85c8806a16342c402a828f232d31ae63a8c6b01d232028adc5e50575201e63a821919851d463a881bf0446201c1124c87837e0c5c6438f7f1dcf0ae465dc5c7023244e2643c30f207a36f4534c53f2185201e8b681bf062e01c40b882b9057e06d41878291207a190426a8dbd0b56147c25a84b122fd1d46534828f05ba1d44403828f02aa05ac0a5915a8ea329a40ca828f05ba05bc16f831702aa05ac0ac814b05720af47738751039a03948ce8c871976462c06487bc990f083463a826b190d467671280d88ea344743a84a69832a29a45828985142a46741938667168e41348d6c3170d6a1dc40bb81791f6a192c08c8095057a14fc1878260a3571dcc29091a989ea1982729ce530c5609828d3c177026e46528cec2f3168932de65b82cb197529a60ca91a714d143062f98d9e94d329a46608a530192430417989aa94d319bc3338a69233a34528d3c0e5234b065406f51a3861e096a8b6c1bf062e00c4017916ca343073426a82baa3270a3c8c94fb18a06016c0ff4d8982ee1af47d840ef82f23624077519d83be46728cfc483065e3d8c0a08e98a33b2f2c4d58bcf22f30cac8bc4a69942a29a4519895b14da0c948bc519b865a3e1a8ccc2ab0621465e0ff850302de0b828cac11902e5464e8638610a323183416f518f81022faa8c6c02f04b5462e18b831122b604b47345177846a09fc6f080c30ad245dc8125189a1a6461e27c8280a30b0a1413f84ff230701541005181a0ca15e42be82d0a2ff0084058855ea2fb328464180e7198145ee02a8e7c81030d0c04051798ade2b948bbcd9d1f89451e19f9146a2eb0cf438150658ab241928b9c33d0afe420486951718c2645be0b282e0a2db36f418782b8a2d70edc3254fcf9f9e37dc0fd805f08ad0b060bb864902320b027cac4751f2945a623a8dae8e5b123c1a0872ca2cf1bf472851658c3e19828b1c97315ca2a0a8b0c5ef20a5457e10d8172a0d741ac0b945518aa23ca28aec5e122b304c415f514d837e097a8a5c5831c7d451e2c1858105a145162ef81c7057d45062ad825ea26f03240c04277866e054481f831104ee1d82897c6c12261445e6e090369b4f120c6d347518ea2285287fc1c5057d420619f85830502140c855472d8e5a43fc8554d8b8142362a83ec30d04c5411e0f5903e98cf04b415c48959b7e41b2297c16902e50206297907d210214bc0408895222e27dc823907918cd27de83c89f6a22f0c848a5489581ca22545745081810242042978ad0a103420483c8bcaa20f05bc8034e199c322aa2882ce0d08ad43f66f784569eab414c7aa8184a1e33ce486cc46508da0f7a040c0810a5e41f6191914a8103020407290d920fa0a3c0f5903f034541f629790fd179e43c483e510182620a448a450fd8a5e198c87e91470d7236fc35e86df0dfa1df41a28f6906020c745e18aa90262192404f85c7049a06dc15f50fda22e2b9a878c31d1b814366628866314a60bec6274f9d82de1d840d14e11836a436a297c52f06463e72344c3230d112eb67e28e11204914be2978bad0cf5430e04a8dad8c96375c0bc4bad8a5e03940408f9d112a0c7419f8235062e43345e5883d107e2eb489b83f50e0615a42c18581052636b4261853f21b13e761a286fd01022b166d58dbf02f2192c04a853f1e35194e2318f9c8a5f3144040857f067e37840d8913b046a3eac18b82670a5e0c8418e8741135620fc85590e90e06140c0e582931f6e0972137d0fd16850206040826f0cf509ce6d58dbf062e4402040c26f04e602048618323068a1bf46df915106460d1437d8da115ca1bf46df915306460d1437d877f051e0ce481f815103ba06c417085ef0a0619543298479090215a40c880c300b63f440ff8ae10c322b12861cb471ca21bf46df907c8103163c13790c3168e0c8c04050c3a18609ca864c2390621431e18b81cd0bbe0aea861c31f062e42b6147859a8303368437081810de1426685c90249c332b9c7cb897295cb1214861427384e64532344d04d0ee109ce1398e1884cb053c132452f8b1e0202139d0c70b1e09cc040c345062e090c37e91411b7e36ac0bc90370c92192c04084cb0a5d09ce72886fd1b7e41b472886fd1b561bec3bf831704de03941398fb5226a0af4185868921322eec7b18ae4a13303040a9817320d3014403d4ae585de298a344cbcf05de29b2139c317037e4512137c26f04e61a241478b7315ca442c1a286fd1b7e441c87e90ac95cb0a3c81f8151213207743b0856901862b9483490fc8d134534139c27301ca44bc147910b062e166e8ab834484e73864247834104e6030c0c8816b218e0c5c1a286fd1b7e36ac7da90f1061e0af2139c341091e09bc34490ff0ad2431c1398b4316360fd41a286ff0d4a1a5407a859b00ce01a428390c9142943de6e081768d1342ac882867c84e71a247288569218e1bec37e86e11b7e36ac139822f21e30c5c7c090f68d13))) (q (q (ReplayFast.packedGroup 6 0x36843bf8f55061e2eb213ac2351baa1e0c3608bac84e309d41808270a3cf184c0ac84390e96115a8f2c4d904bd478e2c9864a8bbb17742eb90a8a3c300cc0b951df89f2432a8eec2a90c91476e09181769bab36fc6d58dd4975b0cbc5d651d9a06e375c842508d864e42328ebc5cf1c3147562e68e18a3a7129c2f34dd582f237543254f979ee63e5a8e8c1490535473e2f78fb2a39b010478751cb8d8247266df8dab02ee0a9c32451c789aa179a8e2d1c516b60bd45d151c585d60bbc5b351c38bba130a8e0c0952327464c0bc51bf84c2097401c8f22a37b0d6c1aa842ea153160485451bb999232a40738c8c807b0af401e82ba98cf071463351b9890a0cbc0c2504d865e41328dbc171235d40961979024a36b0d9c0998dfea36711d41ef846d086d46c62bc8f28a35f0c0c01982b8a33b41e4570519789b2135415f518f9e1a0f6a8b8c56901860a0a8b7c4b9096218a288ec4db0ac1439e0e882be81e7196407950d7836606c41404fbb8476036a709c48b0cc132ce142828100b639ba651c0db20010c0e15c84e303ad0aae0288e6e84f3137c2b041fd83de0a0a040c081231d03ce13c82de810303cc1478e1301020ccc18981fd17960af40b58fbb20a23a1c17090df21ce0b62079c19501e506de258856081e703cc7099079189903ce189866b010219bc0728e1303fa03cc1028e190b8e06040db85a5233a0aac04f8cb285570ccc1898e8f0176400400d90c5055506de1898081066619bc3358e190b8e060410281fd01ca45c40618e8f0b8e020404f8fe721ae1a5c6c7853f036e0f8c145830f052616c41408515043a189464d8ca3048e18cc8cb830281e70c4c3358081066619bc70981fd179603cc2b4857d0b4a45bc8d78293223903ce7f390d70d7214fc35280f2a35f437c255911d8c4a39aa079c09f010244741878281050a434c06184f901e60f8c2d8511d810207f488e90df045e129c869416182c2056c01051ad9e76017c13f51a9851e411a8d0c327227d0b4e194848520a60b4c0c24cb3832a15a418980810666294c8b7919d218a39dc3198637196546761878279057a05c4115516f98d227e48b78fe6a32f31a41948bcca2e30c4c1999001050a0a0c7fd830f057a04640968127026245c40f68021112e3624445517194b61734535516f96863f12155c5a51f4a071c15582bea2c700dc01c82be9e770a1413f84ff0401389e23a8e2698d7023479d40ed98d603b407380eb193d449e2dc85290bc943fe20b846ea1e70ce48b8486990d221ac0104f4789c63d1c15c4f55890a0cbc6d0877f1ea9138e15c84e30579424e1479092a15f42bc57250d18a8e1932857c6c706053ee615d84df21bd2ba6868831093ef019c07a46cf8192367a0dbd0f3036d093e893824e8887077416f4181825a43fa040c0810301078e191834483c3078c0f08fb8830306045f5426f8c1a0b820c0c1fd088609bc18986cf032a384c118911d051e06044fb44438cd60c4c221866f032a1b3c8578ae90462447414582310de21ad47f3511d813e06de15d82bd036e465c8364ae983fa44741478ae8888707f40ca84428d9f1b3c8c75153851e45ba8a7c47507ad44de284859ca25312340b281909c2707f45684db38a061892367c1950d9d2d0e34b87848d9f171c0fe86cf1686384c5e5c5c71c31060619580c90462027c7f386b50d72060436f8db31795384e0fe8973065603242e386490ee2368470981868d9f0c4c2e3914f0cd642bc367828f223a38668948fe68d9f453c2e381fd215e1b3c3378ae91c3244a48a94e19846244dc3b88fb495d32ba48b18d9d1c31465e893824ca23b07f4574911d22c5453e2e381fd229d454610a8d1696872a0c5a191510a92464e35e880681df027c077514fa2524542857c32b065a27ea7c5d0af06213a663af84568aa315dc2a84cfd88c610c2221cb47130a0cbc22146cfa29e2f3c4d586b5065a36845724443968e261474c9150842f13cc8d442118bea102c24184428417082c6838f8b1909082e1058211042e33f20dec6cf0379462e028805504fd46060aa8fbaa2ff0c3c156825ca2ef05c4111420b98ee082c63d516d862e072c8c6509989f2148274dc5ef026e3a6a0fec1fd231d3a6635a8da12131389620a86050bb2438a64bc6410ce907f61a381fc990f0cbc2428e991f8907f60408beb190e07f2155c171045907f60fe874122da0aac3358c50855707f452982ab192e08d407286751c4a0804869801522ee451a712c1fd0cea065464b85830a0639ec71f80c308f238948bf8187064e2eea8b6c1fd032a0aac64b82350c9e19d48b6801500b64604142516d840215f473d80c322da0cbc812917f958a1b028b6c95b1c4b26ac17989f8855707f43a081fd062e199c3378c97046a0394712828509fe080400a805f00aa45dc6ed901904ba05cc1558ef89c4b325c0fe8317032a08d4072805b2196129c28184f91cde096c0728e2501b542ce0b982b70c8538967128642992f07f40ca823504fe378407290b322da325c00a918101ca07f46f0823504fe45b464b86750b02160c11a801501ca0b448bbc005001e0c5c0e6825d04b6157405e4c97992e08d418b80db1cde006c12d81cd228d45b66f0864f217219d43de9180a1730cbc8bb50b38cce31446f08569235a1dfc7e289e0a1630a3c16e4c978cea) (ReplayFast.packedGroup 6 0xc546ea5281866e4a02990c7010e3a125a98fc3dd08da3e4a98ec11926314c6e2ea9094a6330c8c87b4fd3864612047e981e2a62f015416e4f7788fa3ddc7d953159fde05da989cd0304263232233c46d08ce10ba988c463085d4c3e2438f7ca61b303449383e5125d30361f983ed1819409e9709026a6173fbc0bc4e4388fa390a984c475085d248e1f883f712454c1e0ba8736a60b11c46d75071862e06fc8385303a56a1252980d04b20821cdc6d586330c913cae1478f2aa5ff152486e52fd8be235ca97dc4f706f54be61978f86a5ef0cb4820414388fa050a8a4c1292291425e11e9096837700ac0dd4419853210627bcd0d71ef14bd61948afaa5e7415c7274e4588fa391424b4a2b948228ac8cf8952a5e30c8c18f831d16154bbe962928f25db32241c88c90a5d70aec3b582b89d7f056475f510d82621784886915c9e3311f423f89609a27049c78c42099902082468952c989ae4b22974c47d08fe11ec4fa526d819249b2973c47d08fe22da478c8f111454b96064913ca5c7499c17052e1801e001405d4e079c0e126296fca9f233e2ad296ec2db08a14b6e11f853c98ff34f410c8c8298fb321463e838718fd4b66236846708653dde7bb87849c87390c24c52d788fa3eca96ac30b060a0aea969c47d06461c92963c1af258d448e18b825d22460982968c30f051e434a967c009052204ac18152cd914e22d47fc88b68ddf104c3774e71852639c2965c3951aa94b2601d8370a2ff0c5c0e5913522fe0ae2962d2c51aae0e246b052c783660972962c38f072a354a961cc8304263412960cf3907b53c6620b8f18a57f3ce415f4d1782b242c2521cd1714862302725ce2106d6392c27082bea57b32041068d12a577145470452ab89aa136415d4929a55624a295cc4d706e130062f985fd18014ade1919094a56b37a432452b38bea33ea8bfc31722fd4ac646588cd1ff222f2820c47d20814abe6828d150412320a956c13725094a4e0d79292a5570f9449840b5816a0082954c28f06760b72377c2910ddd4a9e26f8f4a9e330a4478c5011894e4042952c47f1fd2060a951c32106894a8601a836e91e3239c84688f0a53f178c15d4e718bb639c294ecf0d08620adc217529b800e001406c5299862e0af285ec31721794a5e20a861508a94a565d3908d18014a4e0d88222a52336fc804528f9abe35ac1c78c8ca51b0cec330526f89ba0daa4d1c9a324de257c1788950a5170cec30b9222a5130504942528780ae00cc03d4e079c0e0612942c47f25073fa40c25281a14e1982776c28f1dd949fe54f8ff5120d49f60c481729a2f0fcc1f288c298f749f468b821918f549f6106820f1909016602c805b2161436e6e790db062149ee23f8498a4f312cc25385e4a2b706bc0da915aa4ef01640288172a12b4254324515b898212bc8ad52759a7e32841258d04a4e711fc19092718932381c0c3526f85f60bbc4d7526d8656403a4d1c953137e0bcc4d1526b9a2a0b2c6754a4387da290a934c47f06423faa933c2bd0b7244662719118a4cb1c7424d525f80f2145c92f4601a3b6180484651c38022001409a45d78bae470a749cdc1201127ee191832113f5075678681d51d260f6a915cdbf1b5605e432580952455498e6e9864aa4c305540fa82e2a4bf07cc11548078b9e201a76fc1eb1dbe3d4a92ec4df03b5496e02f8e08a38b39240ed84df07ad0b5e8e28a3314460ba451f411185ae04428fec00723f94966003800501b5495e00b801101b116fe6dd85bf08dd495617a82f91809494e14d8310a4a3147c1124cd5854a0a8c66a411182224932927c1c500ee088a926c5c1053547d60a591f4a3d3178479541e98daa07a2572c32d15c92e3619b91e8900f17345c64245848a0a9414f8806a4972bd41748b049d5318143078fb69d3708c436e46e589663aa2362cdab2109110e19b81eb065e12148288e9b05bd09b636086c50dba1b94145844304d949260e09224994700640098ca2a48f14fc2e392459d8e11b491f5243811e48fa8eed1dd02ed1a8e8e486a2a483070c12f523f88ea10141ee523d8386089291dc51d045548e612d8533246f137c2af523589c21792919c08f075548c600b801101b948be3058ea4a45b1834330522b8a7e097a21bc119086d16f62de85e6a453055417052278c3e3a92912c0b904b5481e2e18417053509d6199831504e948169028b67240e2d6a902d225240e4812912cc0505da2e8a911c29705bd42e60f58337217148860f583371bc1106620c85c4a43f484c7b1521d85361704321521b85320c425d6c017001202f20a3cda10efe2eb20a1c481188900060a38001028547ee0bb8649023247ea90ccdbf23b5485e8ed8dd71f5d47de6df91f6a42b070403b822ca42747243c15211835e06c4112520da41a3142907c1c10172097a906cb2d0ade3132905c02f0179482614a82e0a40f0ba41788b94a40b0bdc5e65203891a3a92900c1510ec147fe2dc8624a2cb0cec8b251fd800a0372894c339225103ce0f58f5305060c3c07951fb8b8e36ba889c183026e2ebc8288659222547e6140830f20a1441e8839050a3ef1bf40f14bcf85d22f3a8fac29520a147ce2098411053531ae13d8c6aa3e3030c7a951ef8236047c34748078dee201a701c4db1c053ea63068fa8a3db08d46e6825d23d700e426c81d8a3d3)) (q (ReplayFast.packedGroup 6 0xc4268cc4f50b82130a676c2cf05963462672cced059a339295ac4b1051e12cc2539072a54f3c3495383daa5230afc78691b2a50301741be52738a6613f4261526587b6392468152638ee21dec6d08697030e1aae0bb86ab02f148662438edca39f16e431d8628801b003494050bd801a42f2708c00d1c21436e00690da8baf00342eb4161801a0582132c00d04c93aa60068ea8a153003485445dd801a1772874c00d21d1451e006914685a300341684ef9801a3be2876c00d21d9429e00690a6a19f00348674f79801a3de2301c00d0c05413e006904ea033003480c4fb7801a3eda839c00d20e53e960068fa48c2300343084163801a058a702c00d1c09155e00685569f4700347d14ce3801a338a734c00d1cd1397e0068e5e898700342614021801a00828dece1b09620eaa25dc0330975454695a849690f711f443d4f33806e3cca77ec03506d907ee77e82e103f544ae31d85671d1610c2857d0af151e151c54c50af8a9a15245be50a3834219d260ec641238d2dd626990a2938f2dd490b8c1c9323264490b89c6a14716ac2b0508398962cac2b78c46a0ff13d4311507b894e188a811c3211b8337040bc4da39ca2368c5724fef87ee1c9270ac00d04c209740438e149f4f0cd47094f0f861e0c2415c4e5980823c3478d8f0e9c0f18fc29340b5801a02bc05a4deb801a137c80c4dbb801a4a2c8544caf995e36ec65483b3194936ee1db83b91aa932be6b68caf076a35626cac71d2089360e19092849a0f046487b4ceb8be23eca658c32308fa1b0a64cc3f7093532163098bae98f30cc47934c7387ee31be196932c98db0ccc6f0492388fa1e92109cd070426321244cd07f0e6d1cf639e820722a1225e19790ae9127051c6f5488f88fe3fd2445c5cf260522061258d3490f71a4432542098412340a435c493080121a619186571b2a078a431d2631f89217e85a87368d8b1b1437e48579fde476a427c28f060520fe98683eb1245206e19f881a904f4a4439b41ff83fe0b7240fc33920f51c8e8ed87230849206e2bf82848fdf075c15f47e786263e7a137c28f067609ba3f2c44119f11f4e0df82be8fa30c8c82047bda4321cda3d2c3ed09311e7e09b8d84897f178484144bb8442076225ac48708a10d6e6758d2e86af121c2294355820a10121a5c3331cb10b1e6588441193103ce19d80f2855349943bd40699a560e24697401f891611ba00ac47f064e381a006cdbb002a217c006838506ae34ba006c00d1a61006e1909094802b0d54695400d86aa1e7c154888b06b60d2c3e984b5001a064c0ce87bd10ae0c8485182c6801b003400f801b002a21a442f835706aa1e949aa80bd014201a46378c6d070e16bc63944b585521e7c8de888a895b408c0bb434b8f3e0aa4445834b237a21aa1a5c7d105520d6c1a58897097612d425684bf0fca192c7278dc50a7e1fbc9a98827020645323f2c79f0552222c25d84b5095a12fc3bd8697206e40243d287ef033a215c17882f7107e209c18b8f2a8fa30aa41ad834b095a12fc2e385e70c920a743be93530d324d623ddc28f062e3e9a1adc79f0552222c00f8015001a0d5400d81050f4a05c48de843510d2171c895434b869605dc35e877d0c92171c35a877f0f3e0aa444584bb096a12b41ab801f002a003425f8355003646f49a7843510d2118c0b590851efa224c44786630b5e19bc44c864310ae12048e7434b8f3e0aa44458357003e0054006835b003604641a585c70c921dc43bd8da10d2e46f49a7817310d2118c31d8137206e11443d2888f032606743de88570f43120c6c1434b82320d5421a42a98f3e0f8c1aa834b0f76126c39b8dbf1b5605dc0bc86490c96046404a85c70a7e46cc3d08fe70fce0aa43e890710fc90aa61f1879f0f76126c39b8dbf02f202546d5864b0a7e05dc08c83550c92171c8d9834b0f42217c1028069001a005403d8dbf0f423f9c3f38dab0c9614fc3248177095a449440f81d9055231e23f2c2a7103d1eee1a58400877b0ef481b434b8f3e0f8c0c9819d06951e260d581ad0db90d2e1a587890f76213c23f927309321cd439b8da11b7e36140bb8179009204248e486aa8f3f0f8c90b887b09361cdc6df8dab0c9614fc3cf888107f6218c40d90090fc922066d5864b0a7e220440d8db10fc94cae195932a8f3f0f8c43d849b0e6e485c40d8dab0c9614fc6df879f1fce1f9689287e487770eec3255359832606743de92a310ad4d3e1aa835b269d46f61aa835b1bfe32ec8de43bd81420ef28dec47523794d5e2e69302a6ab12ec25a84ad097e1e948ec8892a6a71e9404088269b77127424f8dbaa14736fc6d590a302ed4d3e9a7842ea6a30ed41d98daca69f32ec21851c18b8e14fc8e04d4388da453a675cd43088233aa9a6c5330a6e0a1267ec40f19fa3df263ed2c518f94d2e31d84db1d194d2601a85889f2310c47c88432a68f388405b8f0ca68b085469953438a021caa9a0cf7b0e6d2f5e24986749737164c7594b5d94b217c45284045841a01125a8cb5117362d741768bd6a67f13dc115533d89f6163299dc0550066086c03d533989c24c1299bc3eb0a8e37ea99ac5490a9a24ba999c4f309fe089a998c4f30b4a148a997c63d1d194c061919300a65b15bc723532b87ee03249385329864211fc39253278a9237ea938c47f24e14c9623f8dfaa647) (ReplayFast.packedGroup 6 0x1bf440e8dbf09791e860d8878b0f1a4cd41828d17032e1e440d78345108a42523c6c19703621e2c3db84390f2219b433281af10721fe23c5c847101219a43c5889111361e343fa87a71056472417486c11086065c80c87c1026e1e823c6d2ff20f20c843d4819b0f811e2e17882fb05ee1e2c3c688550f8e1f543d5c31f25fd1e3625b84af036206bc92887cb0f4e1f123c5c78b0f1a21543e587a7862e4c8a3c6c1b10fd61f6c3ee87c5255246a409b87ad0642120c3f1478b8f561e343c5882910821e9c8d486bb06421efa3c5d2ff20f20c843c5478d8faa41e43c647ab833621543d587d510b70c8497f4855896e12bc0d881af24a1211e3328808908b171c37e8895057d202640487b7108a065c3e1866d0ff3227497f87f9264521163db81af10734adc2e3931d057d1fe618b87f8901312dc2608623107220241918845112212040d881b505c60b7c09b830506724cd43e0882b23960612422c8090646130425b8623036206d417b82e305be04dc1828339266a1ec44108f871b3a46e2404c4c1096e188c44f81b1036a06bc17b82df101220b241cc8451072224442185fd1fa520e617888390be23f4a422c84505e2227a404c30522b51ff66f490448fc744440c24211828208423dad02522e23f123d9c339036206d40b2902c8f230c8418e87b28d9f15fc14044bd82ee0a7e08c930481df11f432b401d8362004c0da81af00324a4c25e817122c605bc00e80ef207e07fc171905120320c1419d85ef01b20ae43c886cf0f6a1f04404889f105608c444b80c9053e32e23dac33b06360d1437d877f0f6a0bdc3d847b5a0a60bdc41647918f520bdc3c840ef81de1e4c17887a881df1f8c8e0809f19410076949816f036212dc25784bd035e49448b1817100ce484441e81b510b21f7c423879510b620c4077801d19460c1415c82ed1021007641e87df001606cc00e8197067a435c8e088550b4e027c1f98ca881df20c43ca84b70362130467286250f6a1d8406180ee8f6b1ff43ca81b1002600643da80d9019232da42dd1630f2a4a4c0b781b1036a06bc81f81ff05c641443da833b0bde1ff40648d9f10b512f690886410c7e147494981b1035e05c40b782bf05c6339440687dd097a12bc0d78561246e35341528d0899cb33b467253698a920fc46fd483d868e20f29a3c7c10b9e1ec299ac1b5035e456e15c813122b54c8e0da81af1dcd4bbe32b8593093148de2a48840a383002c00c80ff017520768e0881d0b9a20aa288c3910a2148be31f82dea383173c2ea888c907b0d246e7483390660fcc41e5193862a0c421e7c3cf04b5458e03c9292a28f0c8487b47b783421eda3c5c1970f151ede40b81970f6e212c19081af068a1bf46df8dab2197477468247c386420c8c3e150c1836206d419c81650c260b9a685c51d242133866708d0aa1470bac17a88308873056421c503d891648ba80cc4b7036213040da82dd05c60cec3114f139c36115a3ecc47f090a3142367c5ef036206d481f87ad16e605643fc8e870d9e1f62610c30505b92f4e03b81c1044529262bf8660945b24943b9c3f307e224ea338c1eb1c6114be1fb8ad283334cd446c854711bd00de199913b046a0c4c6e790c50a5e02540cc80371b36073401c8f79228e3e9433880b70ee60654516847d261528b65e9849908fe279a3b9c1950ee6315413a89e28ee70fdc381c8af04ea24fa338c19d046a1d0429783330e0600dc81e8d9b007228b21c0c285203209fa0ccc77306661c0c11a80371b3640f40e68199070219c40ce8a48945b39cc9b28f3a833308d401b8d9b0a5e0ccc381903d03324d1c0d08a48833314bc0d08c21145a06645244c2181f22922516c333046a1d04381852f006e40f46cd81cd227600e47bc9147034209fc79d805500c631f46108275139100de01b852f04b2470415f47738a5e02541998235062643146e7913b20ca3e9473d8f7901f202e48b191230b8e14fc8c9452f846a0c4c78d825b0ee628b42974bd3a6461cda524c081127128b60e584df06663c4c636853309e60b424aac3f713c514be1998313046a096c6de81cb0e061dcc70887411e76033c03d852e8b0b0c9c5e9452f86660c4c6e7823504b6072c89d8dbd0e821dcc79d90e90e06384406782ad1e36137c86280370b0a40648658def0a0614bc63f89548a5f3e9c297495592aa16b41f049558186190c4aa90a306de4bba4aaca49145a25548608a46a147190c2ad90a28b0b0ccc189823504b61c0c1568f1b09be31b42d091470b0a4da263bd23704b51dce18982350666431401b877324ee37aa3b9ce7b00b631b21c0d0990ee631b201bc23506260ccc01b9109062100de1998235006e366c1899198806f1d041998235006e129c2ae838104fe31dc100819d26c931de01b84d302e2419a109c213042a086463b403786661c0c1578235006e44ec7bc85a10a660b448a384fb09e64da632190a2a6cf171c89c4ee79dce0aea86bc28521ae43a29b2c00f000a02f29b1c4bf1c4245729b0c21b23054d7e0989304a6bb0c8488892e4a6b70c846cb535987e6126a9aac4d51be51a9e35380f482bb105c0ae8454a6a7186c30a84c2a69f11fc9724deb846a37aa996c2351c0237ae13f8dcd1bd6096a986cdbf1b5647ea981cda11b0936d66df8dab02ee36d4324472382461c8a129c25304ae)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c879488d851e2dca444c1970f711b2630f845688c30d4c1a884610d921af40c380e902f1221e242888491030b2c68d401b8036171c2e7887526be206242cc1a11099212e1a68353108b173472a8f68907b12347be4833965e03244f148318386146411648118bb60062403c4af03211f7e11a8307052a09746e6803900251f7649187cf9bda40da3dbc3371fb11ea64038b950baa316a3d3c27d010e44b23d0cf730e351e7e23e847f13d91e562ad8de48f270c7c392478b851e4a623abc2070ead1e1e380871d0df61dfc191847d25de4372395c54721b91b3e27a863f0a3d002e00592728d47002c9a9461180164ad2301c00b1c2902d600580b48bbb002c6dd45d780164d0a006c00b001916fe00585be8aaf002c2eb416180160582132c00b04c9130e0058ea88983002c85444b780161772257c00b21d10b7e00590a68577002c30141ff8016413a0dac00b1f6d06ce00587dc8363002c7d241af801618420b1c00b02c506960058e0481eb002c2ab402180163e8a00ec00b0e55006600584c280270084005c00b003a006418281b1002606bc39e8205096e12bc0d993310a46149414086410cc61e7c68382be803b06c400981af0e7a12bc26081b500320ae415d81310c82179200cc01300160bd40d2800b80160674425400b907a002c3d3800b0032004c0d781b3102229a412e8305003a0be442c401d8362004c0d7873d036a18fc16f87a8803306c400981af0e7a081425b84af036620f412d825f060a0c5c2d588450a421a8c3d4400b8026002c00c883d0fbe02ec3ca809f0f41004e41e87870f9e06c400981af0032007433e86790d9e088c8b180dd1f39007641e87cf003a1edc18b878b060a1e1c0d881b5035e342c8b1867b044a088c0ff8f9d0c7e019c0b780c319ca1e4c41980f48f6f373c3e7801d258e0c6c29f883d0f9e12dc25781b1035e089411185ab02de494431f82e319ca437441847878f9e00740d881af0f6e45dc3c348558c1642aa423c31d25fd21163db867a8d4706c40da919081eb1a8c07a484388fe4d72420c3f7264d20e67b392f8906f36843bf91b91f32414a414c1c320c520766f792dc8f9b072c70847c9845600cc11247758212012433f40cd809201fc06646a1852a3f32303c607052e0b820cdc25504a20b620adc193066e400411a827f03ea207418883151ea628f40cd8829066e400411a827f03ea20747a9815b0d4204dc170860d14ad1a866c18a530cca295a17ed1111b09056e19b9001046a09fc700874103ea20742b48f5305fa056c53942fd858a321c7e28f550f0a484c35a86c70f921f340bc8177204a01fc084802905fa0124350415b866e400411a827f03ea20740ad8e010e8207dc7a98a29242e29848108a67106e29c4733848306420cdc800823504fe07d440e815b03ee3d4c8889337105a06145258119026e11d417081730c0e04143ba8f1106ca0e0412f4837a42e29842bc819f0bae29b44168119086a3c442d0825e905b05dc6df882b8e6e4112414c2351ea6256221bd1cd08ea436421b419b833608d43a08f5305ee2872412c25f0ca347341ed419b866e400411a827f03ea207418883151ea628f20adc2351ea60cdc8008e010ad209fc0fa8095103a3e8c1888315104a206c12a817924561ad43c1815b14b22e3423e89590336294a0adca59066e2e3432886570bde0c8c170815b12a5209619b9001046a09fc0fa8fa3016602b405b80951c021d047a981f51b5a20942a38a4a904b289490b8a5d0252104c0a58ce290434d14681481d866e0c1c14a82971f464cb2406c48b1019205e4408c9e84230c9c108481588fa33aa406c159244d202e0da8d1882bb12340ae4809867e29223fcc3311c611fd62388f6c8fd7135499747e3861a43b225dc4d9097509162aa90a483c3092c12241a9835207823eec33720e51f6e096917e8fab0c2c96847d1852e17123e5cb8d0df51f1e1fb8a548f8b02dc8a047c3814236b23e0c33f06211efe190847f26520d140748da48d9f06c40d986ce8f1b02843c647b3886a106a3d8c47d1fe11eb66df873720b51ea6851881105de20323d0c1b1035e326c1038c9c8f3f0c8c18f880a8f23362c81b478da69e03246e1478b834a2042367c33f0d9d1e1e0da81af097b0c5c15c41a58f16107425e88250f1a1e443d487350e6e36846df8dab02ee192408c85c70f3e208423d8787034a1e843d88321030e3614024813b0d551ea63c881b108721ea23cfd0c1081e36bc30987b108c61e7c22a4791901a0c741a290dd21ee1bf438081191b7e36ac38e81790f221ea682288208f2347ec23184750f2220543d883b724f51e36415878d0f511e4625b815302e63b647be478d8f421e2c20e84bd104a20ac3c6934706421e4495690188f2320ac0da86330fa22dcc416478d8f0e069489c86490ee21dec6d0871d208a0bc4410880d0f1a1ec4190847f030e3614024810924c51e360d881b50672059416e478b897a1e3440e878b104a20ac324877b26021c744169045092e0bc4410847f101a1ecc3d8478b8f1a0bdc3c5478d8f1a1e4440b47a1836206d481f4791a42e06c48e482e90e6e20dc21c9045110d1e3625e8825242e222214fc5c7053d1e2e4159217111912f63c687a10f1606d40cb84bd0f862dcc3c847a985ee0bc440644bd895e13042f38345212a) (ReplayFast.packedGroup 6 0x1afa4c1d2d3186d1fa63ae87cf863e2caa3aec937068a1c0438e8c99188d1afe35f8be9188a1d7449b87e90f9e25c61f98c108f9f06543e789371fe22b3a3f4c75d126e00dc33787e907da30943ca809502f21af43be8d0a8fd30c540ca87cf1a0e12623e7c66b25d11d7649b87cf0fd231748ce8c5f01022e3c18a8dd51b8a1d743bd869702f202546f2853f183e0fd489b47e98f9e24dc4c18eef126e06543f4847f13e241e44b847e9993a126439b8ae31fe236fc6d5864910ba37143f481770b8e2a5408c87e7154e0c9c00a8139027a1aac9384983926e0c540ca8eef1baa1cdc59084988f9f24dc3e78c5d0cce31848ce819504ea27ba3e7c9370f9e3462413c6e70949200e34584a48f9f0c540ca866725d2375439b849907ee27c413a8c648f3b209c24c478d8f9e126235fc78d10062fa433781950f3a317c49b819513de2cec0408b8f0cd631846e286bf15c91e7649b879d167a260c4478a808f3b24dc2ad866b25d230c44c18b3f16821e7451487710ef6368434b871d204a05e407484988f3b0c545ef879d0f063d845814c31926e49b44ef4bdf9b7e43ea59ec9df159e43949a74b2188fe277a4e9c3f31fe1200e5f4819513a631146238937100632e44ef4803926e0c544ef880307ee11fc99584990e6e36ac87a8a2890070fdc23f8cb72656217424c880316061cdc19380151b7e36ac938813d0272371435549d3832a24dc3338ca319da0cbc4e990831dde391a4e9cb3b22f231721efd1cd07bd248e0a8826e8f1b1e345f48195188a24dc3358923164249b44e949f59df6277a491c3ed0f9e248c4fa8b41014203246c64ac38142027c561469b88fe1a6c9a7478d926e2f7c62e8bff167a30cc1f681950f1a27c25efc93717be06546d791d9186133b667689ee9947318465189f49b5f36ec9958dae97bf47645ef47558aea1d5438c4ded8efe312c7e289de93530c8c19089f48eeb0c844d4474f8e9e1c62365c67f0d95106e20d83708037006c3ba40cd80360332355c01b0d55374e00d91ee8353006c0d4468780361a1a001c01b00051a3e00d868e8cff006c33f471980361c62252c01b09491d0e00d87428e53006c394468180361a02345c01b0d151a0e00d86829b9f0c8418f89829b87409462545138a26434a6ddcb3d23b22c826d7c9f123b2274a326c5d50c99369619e855b062e08d48328f1b218a02e40d8913b21ad366672881e31681219600d83ed164230dc432831f1ca211f495b90dd0df6132c3bf86570caa15cc2b88b9b0b6636626cec235067a123c33188090afe42041888de10b820b643144d97a5a6312a6c5d1c90e6d360e1f68c249a9b159c6a04c63812a48fa571cae320f2318a68ccc4720f22b3a685cc491b8a2e0a684c49908fa312a4d4c31d13511efe3df90229a0f375439b4ced930627c463989f481e707ac07980c3222532e623f932b10822a0265bcc6326562cfa651cb4126563192514ca29167d32764b8884113e128a66e28af2910b3bcc18848838efe45823efc1b50fbd21fe7b48dd30e35106e004841a90e30c5c0df828f1dcd219e1918d971b7121763488f68909b06c4142484b809220d6065869f9b7e36ac34f48198e6a125a400c5c71d8d1a7e00d817702f2421408480290d3d1ee61978da10efe0b4c378479d86260d461478f7b06a1110e14784428f0f1e1c0f1476d8cde068a357c3051ea90d4e00d85cf0092371489c877b0212047c34b814502f21db435743518d821e0c82991b90bde04dc63c434d86ce46ca0e8c5011939006e0e8888300360d4c1a88f0119da2174426884b069a0bc441a434d99721ee430f816514ba21c20e8cca3110a0d3443887b90682219c060860b21563a5c20a815d10fe1e7490b8e511002206425784c1025a0744890487f99da213243ac2c50e5a3392433c85d196e006a42ec87500350d3600d835306a221fc42e8867069a11ec38a87a38d6a1cd43b8817922d612621a6c34d0f72064c3d1485d803621d400d835306a21c5442e86b50e6a1dc408c817909321924325809507c6171c29f8f9490cf006c1a9835110ce11ec780487f94521ee23cec7010e3a1ee400d8663032621fc64c879c90eb11ec43a4ce394c200623dccce30f7133b667181950f710d3600d83ed069933ae03c810699c7006c23f8cb69973328c4424cb786a60d447804ca386a20d4c00d847d1ffe1da264fc5e10fcd32766fe8383193701743b04c5b8c1e181400c4b8d9c1a3afa42ec35306a22172538c1190b8e3e7a533c33b0c2e1982530c41521c52976207848f08a9292630f88089453054c81e49539d020f7243cc07723ea01c40094191891a058c0c847cb8f960d12047c761107a017404784af01b9006e00d8878913f0d0430f9152913b202433e4889868203023fec7fd1b8921662bf9220877b00d47cd401b803621621a6c34d06a20ef2443c3a50031217677581768e2f085c28f401b8036217214fcdab1b7e05dc14f8648869f4b841be401b9112067c3ce8887109621c41a7801a88c3121c752439b834a004c1b38430869f0d341a9834f06a20c8424184610e2e1c5437a87110d6a1b041cd817901ce061a443c1971106227444386fa913b4a8c3dc48878f720d4c1a88665110e1c5244dc37b06fa129c002836e912f0dbc3fa48958a020dfa391c4a9075517462e887229123)) (q (ReplayFast.packedGroup 6 0xf3633c8401079a222444a923123fa04d42ad8045016249dc00944e78002054c72d849309ce0cf40608895168211b422b86b30cf1139e00081530d0a139c39d46b3846a154c273857f22e614f46e786a28d0b124c33c44e78c3e3462000c001073b0fcc5b79217181d000672d800109260e74200441f9a82334c20f8d2a879b054c2ad848d067a030444a8685008a02e4403439d82a6156c24683cd073a01121e6c153091a3a5c229860f1ebe386c1e1d1c302e50e7604a83c301720f3487f815d826a126c39c86a520d50116878825e8003000472d866316da11f424c87371b562cfa000c001067244a4810815d1d7d000672d8153091a000444a8415082e011419e880716820624261863f0b6220940d881cf15ee139a022c895082e030c0a991fd026a05cc03386a68003198c4e3815302fa030419e800108ae18ec31f8cf31ad64a3c6b8817122f6363466c40019c1a0dd421d849b19e6347439c87111996000435986d71d6a35ac1ce863f0089396e7028e14912b054c2468e97112a114a72ac4d90a3d3856249867c938f4b4c4e34d8186e236020aece0d08720dfc259860f02ba0a6a708c77307ee3052702c4930cf638063058ded911242ac7a481898312115a6e7c5190b612d4601c8e729287396c4a14af79e7e097a39dcb5107e6126c39b873f1b561a6439d8e511ed23ebc57b473b8c92394439d8b3697f7362c24c4b6d97f6485c5b64dc3863e36ee87b82a721290b3e16789449b5f11f499048258172483c4124c59806a1d1a4a1cc591285366647f8d9785ee250a36ad1db11f50b3e90b8904808b33cc21d84571ae637dc1678d1d00021b540224d8d8da63472601cc030ca92de65bc80b10025360e23f88ae99970b2c68e47c1846a1f02655c5af18f51bae25384ab09520a6c3754c8f9956323c0738cca9a33115c685d0ab1e921d8265fcd37106632fa684c5392465299e53389ea99db06fc6cd4cb988fe274239dcdc50b9a0bc45ab42e78e760b9a0b1c26104be08dc0e681cb0032058c7348191082a3f7265bccb716d617545fc4cb78b9e17345b145538aa6156435185a12155328e2bb853c993b24ec2b788ec98cb23f417b893c98c33afc706843898bf119478f4c5d92923da44a24c598baa240a624c53d003130de187906e986b0734875911e85cf0a3c173455d8aba155400c4b7996f2004a1efcf8307bd30ce31086191cc930c6147862121791a9e353849a884b17342124c0d87ee303260fc05d08ad30462d6826098130c8c601c32d25e92ffe787825a97930fcc60c4bb987da30b2403c33d100d2ebe8e68f23085d2e4e8de846e9723400c1224557881e155c62d8b8386ca4c225bcce690eb52d661f983ed18112d067068f491bc12cfe5b08faf17cd2cf620a85c4965705647904b13837e01c47e34a6582ae2992252c5f909492c0e5ee8faf16bd2bce11a825a95c70fb45ed4ac387da30aa54ac40f08ea3e4a533c5d50b9a267a168c23509160cfc2bf88090c2a186c1684a65829a004a514c1b103ee0a0a510c1eb244527d60fb8ef893e30c8c35d49ef9bb60a6a4d4d35b20a5260e0f68071247525c620085b08f4b132c54a46bfa69e368439a847f0f49016602c81a10d7d21e62558ee090e713847ef4865a6ca39ba3c8c53f21b11d767ac91be8d7f016449b86bf0eba1e445f4819713521aec86e83450a7e1bec37e8dbf1b56312c5678c4902f2371411a80951e3637344cc8305028d200e1b384348f23016435f875d17d224dc0cb89a921ba42541a284cb0df61bf46df817902ee37b404b809d0a561e443368c468f2326a41a286fb1bda3684625877f13be15b481291b920a621cc06381090eeb16cc401475d926e19a43328c47032e2fa483c8acf18920bdc3ae83210eea1d044cc475d98920bdc84a90dd068a171c29f86fd1b7e05e40bb809502322e0c83888788d7f016449b86bf17d219a46cc86fb1b42065c4fa8dc313bd1afe35f875d1b321bec02c8197210637b23aec6bf00b224dc6018bff162645e40cb89b88d7f01645f48665126e065c6e783450dfa36ac68582731a31016602c83430d7d0166622805903450b460da8cb31b9901665f4893700b20b441918c4a85a30d14380871d12e2342202ccbe900b224dc247875d0cc615fc40482d110ca0c743c88bb902a2299c30e876101ea035484b82df18921fa443cc2fb14a11fa628c8879200d1e4656181791b7e1cdc6c1849a85a3123c404857f0cc60cf411a8d9d050a420418b80c30f2215444f88345063a0b4442c87e905ee0bd453247e997220bec510479193de0fb43c8475d80b22fa43ae831d0fd219f2168cbc9217e0bdc1688b588fd32ee43e7c1511f5218345d74059988a1afc49b87e900b2373c1a286fb1b42277c9a78b2a80b324dc02c87cf10cb1aec5674059926e219418d8323063e0c745a08b0300b2198c514405982a21d8418b909300b242da432c243068a1bf46d5911713062b8c43283450dfa36fc0bc809521ee046486e853f212a171c579847525b2365c1f183dc95e70d1457987010e3a412c62c4af3a42e4c8423e8b9295c7198c6854983a1ba14fc1a286fd21ee046484a85c7062e3e7c6df8179012a45345dc82ef14a121964328982954f16cc2b98571152b1d3c7594a2995e60bdc59f49f18dfa36ac68549ef96f20bdc61a47e98fd2) (ReplayFast.packedGroup 6 0x43378315022e0c3c1308a3b0a7e155462d864308aa38442e384790c8a1262262c001234a38e4000866f09261314320863f0a36145c4fb8095017202c4532817318be3fb4202811914ca00043378e751d4a11e47088e79a60e126273ac37107ae157471284190269131618a9067045a08ac90a81c31cea02c41288a6502e60d1c70e8b7903e2018c26284569ceb19bc4fb4e5f837e43ac6de4e2d9c5a35c271cc001092619bc2038e05907e34c25c8cdf71cfa115a4f7c69b12b1258619983151cf60d2c4b08ddb1bb217fc72f4961866608d479d8e7b002227ba4a6c961129a31bc4ae4a3b84c2137c12d49f7880a03b2485ce350ab9166e11a80db1cde001c12d82611f06137c2af85331fb1154e9038310898b316c92690c8879737dc31f84f924b6115a168c5192479062606489e481e323a448e8921122e00961f58c6e8003062448c80250002124c07882d11b4a068a168c18915c60004012849309361ce435289f7034503c60789030837b12340a9880681e3009411a8001062e122c2cd906510120b4440d8af70aa6448a012c001004a124c078867902c72a549b140f18002009470284931722068a012c493121619e40c489190312011470281630ab6000444683170926068c444872d018622546f684450cb22bdc26281cd1cf231d4012404587e62f52012c55b075a163c14e824309361ce435280250b5e3e84022820b012a0f2c51d92c501e100966b68d031ade3234295854f004a06f20b1ce05092600040d18e3902c5242e0c4890b1231300e06f8b78921739d470280010312124c5ea8c611806242c0d14c0387e6126c39a877f0cc617bc5f8847d180539d60c489191c0a198c0c48bf115c611f43c68bda9ccf0fdc5f646b38d6626d2702c4931c0a19f26dbc3171b6d059e232908882bf059c0af8b789b030c7418f88e697ff08e400c44c38bb606d20c4c493034606240008235062e054c689848d100e072c91284c28baf31ec46241898bae0624658893e9217054c22b8c5f1d2e2ffc20a855b1a26242c253837906e22de406e80b121b1242e1bf890b01820c2c8634bff862e072c05c812d17fd242e2ad80191c36091400285a91b01175e24980010986175c0d1818911122234396890b0b35346611c85509217225423684651bda198c2a9831715ee073473c8c751062242c1f18cab11962094463490b87ae135c10588c48b37124c68c8e148987130c2498001154e068a261c4930346054c0008d13091a0c5c261859b121608d4832833d100e0304862812d224606c42f285531bc206047cf8def1b66115a732c3172121058e00084931a26068c44490ab23fa39cc2bd81629c73154c0d1831711120d0430a861b23fa448c73a830f039a42f2485c86b1c71242648483e51215058e2a98341091a0c5c855857702c538e62cd84c30926068c0c48e390cf1396e76a8e1f0b6138e6444855323fa0db47398c35995e24aa2cdce150987124c0d181530002344c2468e5b0002124c0d181531c0a224468c92f11c4a0c5c2cd80c123fa39cc71c860f098618ec8a68c3520d242f461b81728b370c5c185859a9c73344c18b845700ba39a470f83111c72096a72dc235067a201c060812d22da49f264ecc9d127d3816249867b1a3338040d14af78cb22bda5c1c5e31705328e207845100c23a922ebc475081e175c0d14b91881e3a5c0a9883d0a02344c18b88890aa618548fe805d1cf239a404781cd194600622ebc48d1722103c09881531d2e37fc76385d71079062624981a303120004553c40f0262054c74b883d1ebe05ca0c4c4930312068a534c88d134921be191831d1361117622e849683bf27747b489e48313000453481df067a08d418b90c520ca06c41408da5050a448c0da85050a0606220efca690b1e090c55381df176e0d145db8d19075a21ba5dbc323063e2cca437c7010e3a21bc8258b3f18ad077e5538a69000222346c683450aa61bf46df8dab02f202548a68bb71ed21cb45988bbf14ae077c68a4bb7976e0bbc5274aa794d20004448866325e20d14331889125e234642ad86fd0e0236fc38e8179012a453424d86fd1b7e05e404a86fb0efe22449788d1907c62a9c96b85ef02a63fb462f83dc954f2f041778a5890df1bf46d586fb0efe21bc6218b290c92192c23e865725ae132c5534d19868a1bf46df90371b5e30b264cc3f725a529a668c800114d2326439c873f0d4a1a6470283f713ed38160f18c5494d3000418b823511121f0406b80d50f9a366c534825a9a33000418b8e051a32326439b873f1b7e1a640bb811902a6396c147833925c5396e9788344993332648258c549a3300044468d190e7e1a641a28d8d863a0c7c57f4d19800238144468c9918a60bc45de4c6589ee115a4fbc33d1a26054c06084af018604b44fb8172967f173484a4af7848a1a8a524c8fd242e24d24e3d21717cd20961548f688003000448c882500023192412c00111fa0ba4630890c8e770ba448646d789162922000c4930002068a359c0c9161d155e73784e781722de21e6c45508a2055c76a439d873a480a000c001081e124c1e68895111219e21e6c001081e12340a988951d2e20f43078f5f1c36003c00283cd0926100405e80ec879b11d45c8839d8c1e155a000c39d0002159c72d849309ce32dc1e68d7089cf000472d849309ce))) (q (q (ReplayFast.packedGroup 6 0x30c40ec474b802e066c00080e1032a09441688821006601ec007816f250e115c2498675062a482c24d87371b563e042f3c2610b6208e499e42d188f227bc5094251800219ac702419b802e0384000831509260d1c16883e3080210142ad866b0b5e16a4122819504a232ac10985e7017202c4532874b1f9e066c22b45e784c20c3c7e7815905c207ec0b98c331e82073427291c321b24c22128cf1904a212645ef873685a3000400b80e1032a179c168880b87e62c6493689c48bcf34c423cc3f314890b4695e82191a6613e429284d92625094678c825109321cdc6d58dc5141e1a6c4a7421984323202128ca170d36257a00bc001234a005a101c62105c5064620a862482eb06fc7878dbc802f064400b8175081e038403b807102de05c45bc8dff1d8e344c7e683650b79064600b8175032205bc207807702e2080c2318f9084073a047be4191802e05d400080e1032219ac207807700e205bc0b88b9105a20dbc218843519fa317c28091fe806300d401884308323005c0ba80e1092619d4245816f1d4a3d7c7be415f80a6015c7be401782ea00041a380e1062a124c00b81911cea156c418920f02be38e430c86211cf200641308245016216940b9900d0349064600b849301c205d412881910b5e419c11583e3106237dc20780e104063df422b84791d1a179c76341918002124c0708175002e0944435866b068e03b4058819114ca05cc0988d3107e62f2460b89c516de3e5c5d5425193ee02e40588a651a3e39747be401782ea00041a380e1062a124c00b82511821119e7358ac284a3094420080ec84a30564418825103e6383422b861917fe0b62128c83121620b8c115822318b60b7474685ab1c42094440584670a79304640686748bcf046498a42039bee103c101805f08a2382423184b302d6179c21944bb881e05ac08884351d2a114200bc493080212ec418800110d60dbc0ba840f068e0c540768d8926ca02f42d58017046e33b4188924d1c3e3d0c988845090d700140e0822d2576088a25dc00101c2124c2038c7701d905d64358c1102ea056403b84ba9ceb19d424591650c3e39d40af8e389ceb070490793331d5505d6608886b02ea00041a3849302b210142ad85af0b5220c4907822b048a38e40f98e54982339d4435817507c6000418a849300ee01c40b7817116f23f34187840518223a6604a885f093539d6435817500020d1c07083151d3216bc833822b0ab6483c73a8c11046e29941e18b909d3305d424984049cf30c3c11c82e11cab186400c47d1882a1f42435c86b02e938e617182e1052a07c45bc4d1f9bee347a6c4d36504561a842598e0898ef4d9471c84b30d4213d42798e548d430d1c18a9215045a419c05e8251002e494a14ccc7704c105d6000834701c20c54702866b1cf2156c9078ea90162299414c8175097701c435041758ab6483c75480b114ca05cc08c80e102ea0fcc60b8d89181d0a662ad920f0162299473a807102e22de47328fcd061e0a6412e84bb0b623b5474c4e75a41e02c453281731cea470c0df90671f423dbc6fb935508ad3aa6960825e9d0338347af82e29cf32d646984e7581722de45c8822304a2387272ec48b0ce939567d3867482eb03b404a80b90162299424d81730e6e04640ba4e399c1232fa702ce111a61347e99f8cbe8d4305c43508b788fa318643e84cbf845639541114c5b8456088c26c8eca96a344ac2194af39bca2d4412e496193ce0324599494d802e00249188190841b320c1068d148f4f34f41078d148c57340c307c215040e347a302cf2f08a1155611a83151f0a3792104d1d913b504362538ef681c33184000866f021a038418a83330412065401b82351c6e0c449268f430536190c25584b30a4514ce11a918b00f600cc8c6420998c200dc333896081c300048d280010cde124c20280010cce19bc08681951c0a479c7e780e10c7e3844315853301da082405c80b123d613645328d130a46115c1bc8b7881c300043378e1100020d1c333866f021a065470291e7062a0384122855502e205bc315882100664a1c03d84570022183c3028c5b0aba13948aa83db249a3cd2315c94d0d36284a2aacfcf01da31ec04a80b901623c6453291951cf114ce0b784c59e16115a086c0010cde1314199862b032a043429980b9016238dc53282351ef2004c5a087a700e2115c31f822a8a670c546ee8195066608d46f28af30aaa0c4462d8e37006e199c630829b1e86376c32186ad18d904361998037046a19bc18a810d26ca39cc004921517a6180c28d81eb0abe12e414d85fe821b0ccc11a83151bca2bcc51d855f062212e4299922118da0a6c086821b029a05ca315c333046a0c5473d834b09fe07b43158cbf017202c45bc8a651c3a486c0b9855d2676418a65fc23515e637ac3ad81c12436004a315c2351ea60d2c19980370cde0c543228cbf0a361ab43159062997f485405e8311002e3d0c90e4645866608d418a8de5147618ae9a6855e898b000418a8e39098a1914028819524ae3974729862b147636f412d85550442086c62d84390c863d0c1a383108c8b131471c807700e22de40a686450c7e145c78946458c8a131403b8e3900e22de40a68417000206543378667092605c408b82951722089412c80e1080a384465f4645898a05c426280771c7201c45bc814d082e) (ReplayFast.packedGroup 6 0x37ae19b81eb035e488a5efc48517be417a6e7c471086536260df8dbd1cbe32ec7874cfd99fa0dea2aace7b196649642aa4d1f85be198267ed28109fa38341414c8582121aaa0e6c13708c105861478161062e073263cc47d0d6a36fc35e877f0e6e1df47e291e3093131de19692f70dee17dc2fd8728989708ec0094c37851e0732173d08d153d03ce19a80f28393072426042c1867e44ec11a831710363e3c0678021202e436a0e6cdab1b7e0b020b0c1bf062e424c11b833b051e43240e681cb05be058485582e70ec12ee611d8bb898670c3c18482bc8e531b6c3944c01a01223523a8c7510e692e9e60085f1174d30c623d8c4a98231b5c33e4c0d863a0c844d24bff925e3f9c56343539b8a1dc46d091b906a6409244cc89909352f7e204871482cb0594642424f9d260c0412741fd8afa07f25e4c77f1b4246e43da813721f92ee619b8e60972318c424b4b73819e03440094af3860a3752561d0d512d929be1f589e2849f4024054824e91af0f941f688d6949b0fdc154c2a91b61291672788e2944311f44f34a1789fe446a099c5e30266439a34ec0a10d39283e05080a911c527de571891892c3258449f49ef9c2228b24afc5591b9d0ac61589198928b0c5c61b486f866e2882435c3171f5920c6097880290170c8443747df800201623d0c2351ea519c631e93548c230cdc3384511866e1842263c4c70a211e7610a8f148f2b0c7c191832113151d7618f8321130d1d2e04980128e072ee449f46eb97b60f945ea46c9a0122ac2350cbed07d62f6a322ce4f153d18c623f89b4877f1e74727854d08be0efa051c0a3123118960108dbc8be724bc499856f11d5028e5ed80a31561139e86a88da897724ac2a688da83f738942ef801883eb0ea496d4011846a07d2000c00103f612ec00881950cd61c0a13ec48b22ca187c3ef401f8aa6007a0fdc0110c62000425d84e7062a18943358131032a09f40fd88af127e440c3c185f320a507ee19881591a2e0a3c0fd817284fb0c5473285ab04f918960088001032a18c431245f3927a17cc4864631800219bc25d46259b06125c39b8dab127a17066e288fc8b7b13dc22841fb80aa07ea2cdc94910ba2512273c011000212ec0ca866f09ce4b9c24b87371b5624d47b4893c84fb419c0df914302e20ae4147827c8b0b398c6bc44e7800219ac25dc011092628b4233c4051a61116e66e820f19a10d661e68fa68697187c0ac82e284fb01540b78b9084b3124c2018d3084a733040758c8283b31c441cf41918322115a0c4c1891661057628c801881c30cc471a4017818e031434540118002005c11a8333032a05740ec879519660574000801703b21e5411a80950cd6124c0708011032a0ccc13e85a51cde462c1158c7b1e3211e498541d989260004070801702ba00440ca8235062a0764636805b1cde379451d874b15ee3e9a0ecc49301c219d400b8493000203840ae801104fa00dc0ca8333046a0c54245865924b207642aa80b114ca1154171855283b3124c00080e1002e057400881951c6e19642458037046a0c546ee84c1082a11540ab8de70c06389c29f81d907ee2e1c90b8c3e83b3126c83a8736802300dc1998235062a39ec1a582590f2a156c05c80b104ba094c0ec84ab002207d60fa86c90621004679d801124a5094e11a8ddd03da094c0d842598cea0d2c73d8333062a09640fa8b73052e0a542738dea84b30c541998e7b0696096427f823508b6157420a8f3b1bde055c1ac4259846a492412c445b9cf60d2c01b8333046a0c546f2825d0172096479d81d900221baa12cc2351bba07b42608253a4362de20aec001002e00dc0ca8333046a038418a849304a6056471a820302ba21ac0da86750c3e49842cd415d802e094c0008235062a0ccc71a8037032a038473d834b1ea637ac04a815d0b5216942d0880b237e0b54318415d81c2124c33a8c0d0926100c00b80011cf60c5411a833304a638d46f58f53006e03843ae815d04b2167c4108e850c4905766068253101a000400b83150f820a5401b82351cf60ccc71a8deb012a056412e803902b90d66245865908b5094e0008315002e00dc11a8333032a03841ac85c1018621ac25d85590b5616b44328e3704b6094c2de924d08ce3a146c984990e6a1e840a3858524e117060008017006e0654199823501c20c5473d834b09fe12ec2d485a50b42202c6f2825d012a4d949b08f3b10621a842de85c10c63119c69986311b264c2a25dc35901c22f5a1acc001002e00dc0ca8235062a19ac3e0835910d6219471b8a3b1eae0a6a1acc001002e0c543e0866b091600dc11a83330aa6065407084931cf619142018c0d0cb20d6400f84771d4a04dc0a68f4309763a144f28015177d080e0fb82028f4327944ca89e70f42269a435c235062a2bca405c333046a464a3efc27d05c51d2e2ad86748d930a5c0fb87de8c4b29bc8ec8a4c8b1b05643644529a4ce31e2168c4d323c909462459164833712ac2944017802e066c128800107c606541688e99092610142d784010ab6097c99d87a684a3000400b819b02de0d1c128819501c20c5424986750c4a202c2c646258b563c2c22b84f50a4a12ac26c862504ba097c017830f1d460b722c6c49301c2094433a8001002e066c0ca82d102de0d1c41092870066115c3a58f0709f6163425c84a90c4a)) (q (ReplayFast.packedGroup 6 0x23a418b8f2b17492ede7f98ba7809232140bb4ba58fbe423400088f10f7e2bea540c47f11e23fd4540908d14ed2be60478e3a9423284439b4a8991460fdc4c34a7591ee2a244208b4a91d323a47f38a7882c31cd439b877f1b563d8c6d88a76811f023c0b08195161d224625991d2811f023c0b08875832a2d822e1c5c305351f261fb8b868e9308943e4925c89873bdc47e408f8326023a0d7c1d10e9242aa047c19510ea05840d784c31232023c02c847b1cce2242396c2730e6d130e0b081af10ea0c5c3318a750e5a2be41a0848f09862fbc5cf82f31479130e09881bf228639948ac821709852be6331808f00b22fbc23d8aef892e1cdc6d58f6917cd21d60ca887494eb0a3c0a8881f1dda40fc3b0808d1f6207c406e487582c206bc047805908f629d448c40a392322fb455883f71b1d023e43a81951112054c6898001091e47f4577808f1c4e028a577cbef17ce24648ea8ab090eb227c0a98001032a198c3058875120e2a7c83c8ba4954f071c94f479182f2192c04a8790835f064c0d74a7d9a1e16c20d7c161035e065448c8bf1065a29f400087df208217bc40f8ba6835f06540b08bf102c206ba543cccb19e506be5438059154e06bc5cf85fd25ed2a9e53e8918950f24640008a7d88fa29d67fa8ab08c8b19145ce4a459b5636fc0bc81770c96025408c853f252128665588aa314230c4c87a48e5865a08c48228e4525ee21ec39a87370e7e15c42fe854b0de236fc3c48c77021605da0b0c19302c120561788b528b0f161c27e84508f5702dc2ad92c10f8916665a58f63160d04ae377812b02263b1a1dbcdc121ba0edc39241a9846e1d6a0b0c1a915e205840d488ec86730fdc597416183520ce459885990fbe205423d84970e6e0bec1788dab0c92171c325853f1b7e05840bb81791422046404a90708b33166453e8fe70d7636fc6c68737111a1eaa2ccc59911c9248e7f38a86902b0c5c82287350e6e1dfc40a82fb05e2286458581bf186d23969808a88835306a447e81a91dd63bba3d5d04500b11e1e2f890408e4f11f456b454391c24bcc49841a986721c9c18f8ef3063e0d1484a86fd0e02171c6d5871d127a4c0459f85c9208a01640a987870ec22234061831f068a1bf46df86fb212a437426585c721ee05e408c80290f56237448782310a8602647e886f1021606a23d5c40f1d8e12ea3c3cc5d148a04c42078ec712651c9e18f8ef3063e0ce41a286fd1b7e1c9c59f87871fce2b323c3c31f068a1c0438e9045154e0162393cfe715a9133e2fe8f630e4e133a3a1c47b1fe116665db86ba86730ce42cc87ab0fbe11ec3a18ee711c91d0e23d83f70e861e1c7268dfb15f20c6c18e853f15de18340a88fa91d660b843b082e3060e0c3c02d86028f570ce42cc892311a21eac472492386721664491907914e9248e18f92ff152116662cc81af124636041a28daf84e61bf2491c7df08f60fdc448cdfb093214fc892873690ab0c747f7474388f622422ccc7431b5e248c2cc88cf1b024bfa2ccc743124636bc1fb859900b211ec7268841063a29da2ccc88d02a6182c42a88750ad2166453b4daf8e860c7c97f8daf00b211ec7f788da9b5f22340a9860b10ea2a8a448c3f70f251d0e249858f068619ea19ccdaf15e21d0c0d787df0672198c58387ff863a1b0a19cd2f10d8506be18b8339051e207c86390c9035d1d4e18b910310551d0e3a188f3150a1aec191831d1696248c583474391da198c3a9805908f61d0c7fa8a888e870c8c3a1475391224bc43a186bb15111d0e23e909521ba078c96984cb0df60fcc3bf865725ae14ac27585b30aea1d4c3ff87429def0fcc5b74ef38d861f7a6d7cdaf1dd736543ef46c388f61b0a6d7ceeb1276198c18f83451b5e24fa777ce510dfa36fc7f38a909dd73bac3318e510dfa36fc7f38ad29dd73bac6c88ad69b2b39446ca87009dd711f4773c31f0d8519461fd80b70ab619443e24ee18916382c30583cc9dbf44fc7aa4ebf8c3a185c75ac0f5110d0e6e23a839a83ab0fec0ea4eab9d56129c6f14eb386761834754c14b24113a8e241884b8642394437d86fd1b42061c4258184910f0f6c7198365110d3a6e004800502d13a6618c8310991b4bb46464e95807e0dba41ec62723fe140441e4e7b819e3fea610c307184139e614a81291f1939d605a8e608ff30a3c9558521213213d43fc4e6f9cde31426f5cdeb003139be2b78b2c9cc30f6c1ee8367074e004a066c109024203320d6c343035931162418c4497a70a8474d4bc98252069405a875a835b2f4c0d68b9494670a1c11b8e5e87030c3c1498380910701e428e900690d706e4519462580f248ea093c625024e21aa2dac8831791029e2428323068a47dc37d86fd02f205dc6d0877f0136029c8dc81871f8a414c084804904d2000c36e87b90b6a0bd436d4e318a36070c116468383d647d434187a090df0cec91641c98c1a498403c8edf03d647d4111886f0f6e033c0e4801297a7495417b8a6a942f43bc4fc468381a2033c5e980128c4b08d4312406b867638c47938a170cc1011e1cc80470d0601aa72fc127025a004a312cb130c4939762ea91db1bae43425e7cbcf172d29863518a609c73049c00941ad85f6288a0d5c1ab035a1bc241cc5cf1071109620584248e27102c3898f689c6f072c0094e118db6000a702c56f10c5) (q (ReplayFast.packedGroup 6 0xe346b04b918bb20acc5c8425384a634c237cc4650df12ffe3f190d291930c3c18488c8807b0c3c184803c91934aac86f47c79cae1f1c4644b018bbe176431d8b00976f3cec586830f00792e4670b8ef8963b118c94e4b0d98963cea577c1ef01ea2bba553c30f154e1f8a408c3130b4a3d94141830f047a13e49558018826700f4099881096170c3c14984c10501233645e8f6311992c1e6ae844119dd11e623c88c49603130485541918322114a57ec235062e405a57cd0eb04fd018603081ae8eb708ec3ad4aed881e46d256fcc5507ee24fa4b7c141256518b625584a70c59161e4f48db112dd0ede6d883b689cf0fc44f140ef81de139c0ce805889cf03bc2c3819d09cd20ce56f8aec89cf023c0ec883300021afc2734833833a00045614591875a066483a458781de06742c381d90b2203bc419926d125520ce23f8833081e11d4578cdb50ed120ce337883295bf217456f4833a4da2bc449a458781de06742c881d90b0e0004419892a91cf2e9c0c2483388fe4b9499586c11b7e2ffa2c3c08f03b203bc2c88587065611fc47388331fd5239e23f932b11ce24fa2c3c1d90916199c57c840f08ea04c421985871bfe0e942154af995e230fc995893495e311fc7f4885d269e24f22c3c40f09162e0c35185871f4d164607781d9011e164243fc9e5134e21fc4ee4aef9e5200622c8c591033a00043338313144225b411889e7065a125c39a913f268120064ff8a77116d16460ce89d10b2219ac400458b8b1622d23cfce191fea11f43cf85cd1401200651089e5092e1cdc42e8dab13ba1924207813110012a5645a88b11b06217253bd07912f129366da873693fb41e44f1492d949a38644fe85cd13d1164600089e3115e29344b6458b91624b9c42e43b793fa21744f442d3862e440c8b340ef81de076404782d30b160edc4ef458b81de2fa2169c0ef05a63092077c2d30e020764047858b01de16441db8a768bd343544bc40ef81de26d22c8cbdb0bd227421dbc32b08fe0eda2c5c5911512162a424c93110ba24b22c5c58b0b2221240ec4a85a1aa2ac2540c00121aa235253dc47f201e2edc942458b85a607642c88bef08fe29a4195847f201e4a1424b87371b7e162c3c48ba694d321745ee49cf90ba246a2c8c08f0b2229a456189e526020c5c17891030e6e126c1f289cf111a269a534c2d3011e16444ec930113b60bc4534458b9ed21ddc39085cd104a21749a88f7085a7162c0ec85e917d22a543808a8503b2162c077c663065611fc53d900f092e2a0439a873717e22e7c6d0877f01de0b4c13486dc952b162c544c5e903b12a160ec858b0bd2162c0ec8a8510931074195847f201e125c9428737109236fc5d34a8588fe29fe5778bee94f749b448c458b8e02023c0ec858b011e07644da8a778cc63944510932094eb4afc1ed458b93be29dc2078a7502623b1c2e3858a94ef29d472886fd1b56077a53ac98b081e11d46da87371721262e4df89b70c6221724bdc31f0e5520ce419893a87d70fac4e848f7a5fe236a474c95905de269a473cff71f91233e3b8877b1b421a5c8d38184904f152470247d78c62210238ec32b08fe4a1480784970092032c39b8dab0e391c060ec870115f217a43eb47fb90b6212a3ebcbed03b20cac23f80e5250a403c24b804901961cdc6d588490e3b36c434f45e9865617a2380c08f03b226d44f1831f068a1c0438e8599894a126a2c8c08f136912fe4f184a587e227121a8c4751b69076657881618ff6023c5868d0f0cde06743eb84a502c20c4c00087df0b320d448cf832f08fa239c5838b0107ee31e425f84991bf6391c938817906ba2bf439c859101ce07622ccc32f08fa102c8228ff7201e3914820887b1e021cd439b8a1109d617dc29680851b4236fc3c488f10b3240dc2a288268faf12940b0819d08fa0c4c3ef8a8909321cd439b877f1ec643d44bd44a582c2262c5a5819d08fe1f7c47b83f709321cd45088da1211a2c2a0b0c66f1b1a0674252847f14ea1f5c4678a8514fe1f741fb813114f6126464f8a9502c201623ebc47f0fae23a447983f3163912960ce84a48faf11fc24c93270e6a1cdc5088dbf1b562c1c0bc864b04921ee2252ceb308fe3fdc53a8fc520a613ac19787d7119e2a141fb8c790ad61264938932502f205dc50885450052047453b801709493ace476847f06723fc26c6c9631316261c23e8841033a228a687cb0d0cce1fea53bca7711ce41e458342fd826e0bf2665c32708fe125c942900f0e6e04f46df869f00fe05e2642d0f50ed131de096817298bb11fc43d84970e6a1cdc3dc8dbf049205e2586c08f12fe17b458740cd864211fc39a80cd0e6d2a06309815923ce01e428e90b31f7d03366d08dbf21ee36140c380cd02f11fee59887fb033a1fec54087df208a1cdc57dc31322052a0604787fb12fe0c4c57d8b0d150130de1f6878c9503233c098847f092e1cd439b8da11b7e36ac7bd90370c920a3c53d85c722d22a02586c97f062611fc24b8ff50e6e36fc6d58f7b02f2192c145828f0492239c19386dc95f711fc42e8b2891d3210447647fb9662023c4bf85ed0ff6023c70a897f08fe125c39a87371b4236fc6d5817902ee19247b485c7162223a458683171e562bec1939285174e403a586cb110c92171c325853f0232025453c90d5161a2e961fd8f9491d3) (ReplayFast.packedGroup 6 0xa2693c8dfd0a4a31fc63e8288855b0a3c8c08bb91cbd086601e82ad0a4204c42b28527043115963e38a4f104a1762290c17305b60ab42d68493007a388c19f85650a424b3c2ef8cef02ae2ffc100919718f5177e74d8169060649dc02f8eb88a4316b415682db0aca124c01e8e23067e148410c4565892600f43e385d9104a293c2b28059081e2ffc2f191971706100c74245d99b26232c7f88a0a8b5b124c01e828f2302388c5dc8e5f0316138c7cf8e3b0b5a176c06d84c1067e27d414145ad8ff2223402c847b051e46045dc8e5f1dfe3c347cf92791bfa31f41448219892610144f782188acb11ec24b87350e6e36846d585648a43465c290909909662c2c88c457992264d5c4874477860611dc15e45659896423451a8db11405144e23f8a2089fb125c39a877f14b23d8c0a3895088ef49e4002820086e7434c14284a724f249643f742db892600f40d142ad807a124c0c5421b939e247a0dec3270c89062e33581a2807b064c19e803d03161f3c58081bd01aa035c72f82bf1866086c7a686430c1219649b082808437062c01e821b037b2c043e7833d0ec2053c0b582bf18663cec8a2828504fe160410e82bb0c85062e01e818b032a124c7ce8493032a00f40c58c7501aa397c156889f037a01dc0198f0f22e619f2156c03d031631d406a8e5f0926065406082ad235201dc85f8265095e3bec7818df30c5230cc84042ad832a00f40c58c7501aa397c24980c1055a42fc7a582bf1e1e16e48408628855b00f40c58c7501aa397c1478151055a3a1a157c4791bf50ab602c847b26760afc2e39150851323047fa8a0483f315944b8418b8926065401e80c103f2062c10d876102d60a2433e81fd1036473c6194289807a086c3b0816b032a062c24980c103f242fc19e82db235a30cc2dc84c10505086e06a80d71cbe49f20fcc28f02a246043b0927d01aa397a0c7c8b921aa2122060c48f113900f601e828f02a23a1c0608171031e4cec15f418f807a0654342863b103d030601e828f02a23bbc879805902e60464416403d818200f40ca833d09260a240b8868503f24d8c8a282bf186611dc7a6821b0c8609fc140867b031e15f468485790b7d07e60ca803d0512030403b81bd0d0a30c402c8493080207e424c87371b5617642ef85c7092619ec32081b10c8e16c20fccff703f10a26060803d05123bbc0c081bd1862065419e84930cf648ec4c1851d201608b451d80bf067a49f46198173050a09942d4809301da4b647258c7d203e217a144c0c11dde17842ef833d0c8230fc5c8822c8317054c63b81bc81833bbc01e80c1031628340c5803d1dde03048868195067a124c33d82ad025a233487582890b4a144a144c8cd092630c402c86430c5a0dcc200828918fa16b424c931310990ab619e927d02e630cc8d64289867a0df46f7837b09fa035c14441f98e062d647b1890883173bbc0c585df1e9600f40b78195018218ec3208c3100b2124c200876519c21d6c24c93451099062e77785d90bbe00f40608c3100b20cf4320818b056a0abc15b85ff00320c4411d8e5f03f2082c4268a430931062e77785df092600f488680c108ee0cf493e817303161cbc788833d05660ab40eb85ff1e6d030605f8195067a054c0608ed1037a030c096927d006a00cc353475b93ee290c5ac82ef12111a9e03385c70c76190422b8ed91bde40443538703256e27da353c493080218ac3538caf118516b65ac8924807b3bbc0ca833d092616b4768803d03021d6c0b78171057e3d3410d86430cf630cc140827f0afa3c14257475b83023b4419e84930cf6260c28e822d0eb628ee158823b1cbd1d6e618817324fa09943ad809510bf217c24b403d9dde16b4768803d141b05c415f8033119900f601e8eef0b5a3b4461884970e6e36fc466906d057d23360eb8f170c5a190a01ec5ad025a00f419e817324fa46b2426c7371b7e1cd43bf88cd1fce28347b18a028b5b06547778f070bc217642ef8493109a05bc038817100ee16242d68f0f0cf6190411281b115dd16b62f0833d0566385c18885ff047602ec009811708ca11b486c83d90b5a09e2426c1951dde3c1c2f0884d147619041164a3b867a0acc70b82b7147521362ec85df067a124c09681c51e1e49f4426867a9887310c4f88acc9e0f124c78385c718624542788cf0f23593c1e19e8153018206f40968173112a409c01a846508da43641ec85ad06a906f668981bc9df74404132801300e2401277bc9ef09313bce4f88abe9ddf06543424ed1891a054c6898807025a478415f4e3f87da3fd45604d33a08a102c7684c019802245a10cc2191a6528ee188823b04ca05ca1c0c33f22760c5c3e08317046a02dc0578afd04c228ec1c080128e33125c39a8da10e6e0cbc7229041204a46e43c4852b09d617dc21f87191e0202143794df58afe11d42458e3f0c2a186c07a90970d46178c1b28df49ddb31e4775c6d7134d16ce2758dab0c9216cc394cdab0c9619243c486f1099614ac3944eb3916e3f9c4bc4e578c1a1842702c80b068936360f78018815f08ec06783a7015e024a1c0c0d1070131e623d8b2097ff33bc5ff8e7118f135766f791831a1f140c22b4bff867e196430a8bfe99df160c30d8fa698f313047d34c4b92ba36c44a54a398be228e2131c3d304c530c623e8c30987f07bc28b822a984b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192a066c32108fe125c93492850e6e36fc3c480cd174d086623f81f903be125c39b8dbf1b5605dc32481190b8e08640ce8ab08433237c3c788d519961f9c46941f9847a00f410c85790592162c2d681f921aa00f439b873f1b7e36ac34c817902ee192432580950232171c29f8cb11c0a0afc2cd89da8b5b16b44f5930113d916b62d6873703f116b66d58f69196228022c5c2c9043215e40ce90d5047a00f44d989c11fca0fec43d84970a7e1cdc6df8dab02f205dc32480950232171c53a42c9843215e411e803d0b16198c4ee857f21aa0b244ec8d9307f6125c99087371b7e36ac0bc864b012a14fc84b865307b616c41a2880909ae0c7416f89ae8b170674331898a8af3086411e81df007a124c0d1866f0cd6162a10cc03d047a077c457819d136a08642bc847b13be09ec4f18847134d15e601e84970e6e36ac6d889e2843300f40ef823d115e06744c585791442125c6f482188af327944ee82c990ba11ec590888d04930bc44d3423d8af211fc24b87371b5636fc39a8da1053a05e40bb9009012a0464324864b0b8e14fc12485ed047a067400682bf0cc60b242d6832f208239148dc81090b6516b65f28ba90b370fec441918e8b0f11fc24b87370e6a4a1480787890de2012470842c988fe125c39b8dbf1b56192c0bc82490e6a0c9c94282c90de1003623f84970e6e36fc2f68179012a4024249867908fe125c39b8dab0c9614fc39a8da10afe161c1db8a6910ba0c9c1fd90971742194c2d883db09ae00322c3c57f17c60fec84b86530b620f6c40484d705be1a8c94a423d88fe125c39b8dbf1b5617b432485c702ee04642bc873503be00f4249876d08fe00f411e83330cd630cc0a3859a8afb38943058e0b0b06160426081fb232e190a2bcc1df08fe125c39b8dbf1b56192c2f68177023205e412486490b8e36c439a8579033a2fb22bcc91d06261f9c7bd91a1122111e619082db9eaa3d120efc1df05b615e423f84970e6a1cdc3df8a19209a2b5a0efc2db0af203940ef87bf08f115e644782da8acb199c0d144798cce2ac216dc03d12da03940ef82db0cde00f44fe42db81ca0b6a13dc6131655077e0ef847f1fea09ea1b9c1eb1a2d0a2672f82b884f72b540ef847f092e1cdc6d5813304f620cc2218ff9051109ee14e827b03be11fc24b87351b421cdc6d5813306e611de19383b788fe125c39b885d0f1229ea1b9c47f01e60a2213dc1df08fe125c39b873f1b561a64951827a83bf00f44b68fe70d7a1df40ef405180a23c920c7c03d12d904ce099803d031e0dcc45090d5115a0a2c39b8d83092d0a2e6d58fb51489063e0998213007a08f418983b708fe125c39b873f08fe36fc0bc80951b563dec0bb864b05160a3c08c853f031e11dc86a824910921bdc1ed832707c615e223bc8dd1ed223821dbc03d02662a5211ec21b08fe22a2099c23d02660dce23f849705231cdc6d5813104033ed48874133847a04c40998bcb221d04ce01e8133047a04c41098291062646bc147896712ee3fe44bc82010e6e126c1fb866b12e908066df8dab02f219241b9820085230a4423f8ff508fe125c39b8dab1b7e40dc3248aaf06e7171c522429192d218c47fa423d847a11fc24b87371b56084c099827b05220c4c8db8327201e030c1628333061e4612181c01704650a46189847f092e1cdc6d58ff505120a3c15691ae85132a947b48aaa84f73fd45598f69157108f60998213007a08f4189827b051e46da13dc28904f625da144c92d0cd61e7a13dc94b05e6259a11ec9b712d247544df42198b0e0edc7b4897684270d0c16d42018142027c4b541f99442125a0ebc327251104ce2498219026619d20c7cf0d10e60afa099c2db066604cc249803d1c4608640c781d7023204c40b5820104f631ec65585a50aca0a0c8938c1f03f1080610c862700b208046f7835a840331ec65585a526ce15920fcc3331cbe08ec15882130b4a46220ebce23066605cc14881571a26080488785e30bb606c40eb91ad161a204411e8aed03f1075e199925901b60c0c0eb823b0faa461c1094201851231ec2d283731f760a0a0c7c2db092600f471183330266086423b8d1308f204c4096816b031e2c34970827b040203b4958427b9bde115c8938db3095643820c7c16b0262124c01e8e231e66063c02d805d08ae449c10085650ebe09ec862456585020c3c4648fb90b61080678c83e30b52126414090f90e6d063e098803d1e32397c6f3823b0562431410082810b5216943af85a118be0f7427e818f07da292a27ecd031c5e205c50542019bde343c1004479892600f4711813305b60ccc23b82191e3205cc27e840f221e178c2ed81b108f246b41418f0f163a207223cc15701b611e411d828088f3103c40e846308f21486526849889fb05cc09b803d04323c6409984fd117a2a54193928289fb00f42498e2302660b6c199847702e6055c14484fd235a0a0c18785a91e8e03b227ec03d02e604dc10c80c3254a1e7c4a54477807a11dc148817288ef0864958803d023204c423b92e122fa016c0bb86b51b421dfc52c87b510fd11de02c803d1e32397c11d84fc85233a6c181830b0522177a144c47704020c3c2be8372826704cc24982190ce904ce249803d1c460ab41479181066e086401e8f9f1dfe05cc27183031e1a056492c85ff25d20a242ed8a290265) (ReplayFast.packedGroup 6 0x125c0a0873f20aa2a7a07dc667013103ce14e803d01de10ec07985ed06e503ce14e803d02c20cac077819d251249b4469409981320a7401e80ef08f6023c0b080f301f603fc0ce8ee7137d03fe23d8ff5116903ee14e803d011e02640778161208a1cfc34c8e51136a067414e803d011e026407790450e6e36fc0b087350efe466c75980f30cd606f2079c04901330a7401e80ef08f6125c39b8dbf02c20cac942873501321074195829d03dd026614e803d02c20264077847b208a1cfc34c8e51033a29fa04cc29d007a03bc23d808f013201247fa88b510ba22c204cc29d007a03bc23d81610656026414780f32266411494287370e7e04dc6df869902ee394408c821b062614a2079d04524da1cdc46e8fd511c10266195926d208a4a1439b81411b56243c7b4891280930a7401e808f12d900f60ef80f3221a178401e8163009202640a380ff0271012601e84931c5600f40ef80f3221a45740e385e1026230cc02480fb21aa04cc28887e70c2237ac2d689b303fe46c2099c03d092603cc3b680fb007a077c079816300b211ec02485ad0cce3bdc39a87370efe36fc3228f631d6503ee01e81df01e6058c02c847b009204c44b4866f193e199c77b89670ea22002079c1df0266012401e818f03f2051c07d80f313e643544ec828b105503ce0ef813303f203ec0a3818f01e6012401e90d504060bec4ab420385161cdc10141f981e6012401e81f9049226bc3ff89f2840741144ef41f9809200f44f281df031e03cc024803d03f20bc409890d5260226946fa89b083f303cc1a18e14831f01240c74133842603ce024803d01e606744da40f381e6012401e805908f604cc0de8ff5092e22a439b866b06263dec1478ff5259906f623d90451fea1cdc3a288b2826703cc02c81330092077c01e897712d22284822831306661cdc6df8dab1ef640dc324864b051e0a4c4b585c70a7e259c8ac8ff9038e3acc58590971b1903ce079813303f2077c2078049026200f40de820308ea37d476385c71b6a38643c18219114e1c6c45b420381e6012401e82030cd626d2101c1bd026607e4024803d040611f42f489da8407435417389a513b627647f38b431ec106f6079813303f2077c2078049007a25dc4b488a112ce19ac4bc847d1ec21f743c1835112d503ce0ef8133009200f424985ad0bb219d2024c1df01e6012488680ff0132051c2f0803d02c604e60b4812b26c503fe09885e1186603440f68f8904fe0c2c8f44049809203cc14e81df083a03fc19082fd013103ee0fc80fa813301e48024049809211fc24b829103bd01260ef80f3033a051c101813908fe06f424b90d5033a04c420e829d0e6a1cdc6d08dbf1b5605e40bb86490c96025405280990b8e14fc0248327174a2e720dec1df01e6067403c814708fe04c42078173026e125c39a87371b4236ac6da818508ea06f2101c29d157211dc54f4201864211fc0f788188093061c0c2804902120494354867f105e050442940ff81fe0c8423f8f4503de4c0a07fc1310d7a1df410040fb9a2604c41478337230205645958203221e05cc30c85e301fe01cc07d87e30032004c1428539012507be6d0818703562e9a0a3c28f03d647d48c0924f0026033c11d8f52827303cc0ce8e1481e703cc01e84930eda11fc77b803d092638ac39b8dab03be03cc88685e1026204e472b84430fce166c55d413983be03cc886816300b21cd46d0908d0e6e04c432282c90cce051c55640f3807a124c7158609027204cc23f87350e6e36846df8dab03de016484682dd24fe04cc07981df02620c4c33581470c92171c7958fe7122907be09c803d0926068c0ef840f0e6e36ac6df8735026603cc098866b028e393c32485c71d8e3f9c499414786660c4c3bf8da1028e1ed40f785b2827311fc24b813301e611fc39a8da10efe04e402c862d05bb0a3c19b81eb23ea460416e924f002604dc11d91f1030518b684682c9155619ac97c8aac82731cdc6df80f302660a740ef813103f204e46fa866b0bbd04e639b8dbf0e6a368423f841d15460c9c3168185030e1fcc09c462d8e6e36fc39a877f1b4211fc193871b030a061c3fb8139809204e435540f381e6182623f84968bb31764316856281e700f42498e2b0e6a3684099847f007a124c3048bd701e6068a304c6090e6a368439b813308fe077c0988bd70c8a0c9c846818500b204dc207848b02e6115422980710c36386a322cdab1b7e3f9c6d889108c13182409981df17ae2ac419f87371b560c4c3248f7b0c96171c149853f22b2425c0e3801903de2c2a316c131081e122c2ec83d11bfd182639b8dbf0e6a3684099847f0926177c30480f30ce9182639b8dbf0bbe158c39a8da10266077c01e8bd70bb2016484688d3206e2a822efc8d5206e2aba2ecc131062633bc2d985d922b20af496c81c70526130462445d9867e178c2ed84c100320a047b2853d03da379a2d9caa70bb630ca2d6c96911521f5c4de459b9b62301a2c5c28f20a10dce96f8aba85cf26cc0ce88ac843326fc0ce88b483f30cdc1b941df83f2063c10c82e703f2077c133829d019a11fc2c5819d15763fdc7f490530f6a46e42f781371e422a7c84691051569162e46e88d510ba15e633788e085cf07e40ef8219053a19ac13380cd08fe2acc42e866315710b261738ab4843317b410c423d919e)) (q (ReplayFast.packedGroup 6 0x53c08890bf06223a3411d81a510060992164c03d0632064c23d80450682123c07d84930522126439b8dbf1b5642d404a8405007a064c07980450ec2035c07d80d5034a1e0472491dd1a050a4623a814f0292044407f85ff062211b411d81a504ca0d9c21a911d080a0f5a13ec193008a016423d80fb08ea123c01e849321560a4413e857b0aee16842d4837b092a357c6b98737087a1bd41d0846f229e10441b2801884fb42ac18c83411d563b04164827d02a24742164c31115d23bd491f4291808a42ac0c980fb08ea123c24980c1101212dc24c87371b7e42d404a8177023210d496c840512a50a2e48c873b11f9084e17b821284fb342c202821b9a5a34ec2208ce883bf360439240ff88ea11bc1d3839a808b065407d80450326016424681531d4a03fc0ef821b04fa0fb457189f1158109f62f7847d09323ddc39b8dbf1fe2177a10dc0ff01f601140c98059091a054c75285ef03be086c4fb92d70f0636ac25d864a843703fc07d80450326016424681531d4a17bc0ef8f771502245a07fc19501f6064c02280ff0d09080e207889483bf064c101870303be086c39382488437027c1df8c2c840703ec0c9804500b2103c10188952251080e07d80450326016424681531d4a103c22980ff08ea077c41e93090ede22547af83d3078203b207fc05908ea12340a9840f08a63a941ce83a50edd011607f821b008a080c1f68ac0849b238c1f68aca8437086c07f847b0326092423d8193007a2fec54787dd11a10926471878d159507be23d888b126103fe0f7804501fe0fcc55f40ff88f607bc24c87371b5636fc39a804501f611d41d680ff0b1e05e404b864b0c9236d426584090e2a14b42a786e90e9901160ca81ef043609244f88044849300f40f7821b04920fcc5ec8fe70d721b7c04f86bb06020934137c2a3054a44e2124cb8b13e22d8210dc74303dd080e0c988da83df07bc1018219a39220aa101c193007a130a0f7c1df032a064c969891883bf064c49f40ff81fe064c41f847b032a077c7f884990e6e36fc0f78203206e326456342038fba2aba0f7d0371859077e0ca80ff032620fc23d84990e6e36fc600817925a6283c49941638f0e24f207fc19308f603fc0ca816301f6054473c849302ca077c0f7820304322fb44f8852f25a508664208c73193229e2101c80708d2080c5f689f1064614bc392420388ea0fdc29041ef83262b7c7f88ad683bf064c0ca893f1276246419188f682cb11d40038005025e0d9c1cd817308da00bc1aa83d882c724345de8841154503fe0c9819508f603fc0b181651fe20ba4558416381fe11ec0b1849902cb487c56f41638e6a1dfc7b182e9124103fe01e80ff065217f472181398f9223f207dc13903be058c09c819301f60594566808f1b220bdc59b41659b2e023a07dc0fb1c02058c09c819300b22b340b28d91165105966ca88ee82c704e40ef813901f600f40b1888903de2e0417b8c4082c704e40c9803d00b211ec0b1816504062a4c3fe8adc840711ec7fa4165807a36620b1c13901f6064c3e7866302c60594552885515b5059635d8841063a2f120b1c66311ba243c4238940827303ec09c819502c605941018e0117dd058e09c80fb02c6023c70091db1b7e1bf41018e511661084e72888f48407476c6df87370431058e09c8153032603ec444803d03de058c1098202843311742e8421385d20bdc13e8bbe840700f410186d715221aec18e8b548407030c01e87c91b1e07fe01e8a9082c7054c0b182e905ee09f448941ef832a0c640f741f98e6e1cfc6df86991ca20bdc49141ef86821f3c705860b18d6154c74b4139832607bc02c847b208a1cdc6df91db027107be0f780fb032600f402c847b208a1cdc6df91db1fea07e442e8a9a83f3023c01e87cf0cc62a2c42a8a9883df064c01e8937208a1cdc6df81ef032a1b520f7c193126e411439b8dbf03de476c04741ef832624dc822873f0d321cdc6df847b01f600f48ed87f111f21f3c0dec85d120503ee0de80fb03bf06545f341bd81f6310c07d8193126903ee07d921702cb00f443a4139832a00f447d8ff5151903ee07d808f02464c6404791db1b7e1bf47288b3281f7064c09c81bd007a03ec07f8dbf0e6e411402c82f505ee29640b28c56827304e40dec32326360c8c01e8163031f1aec5484163807a23f209cc0ff05d22f0207fc03d171503ee8ed89051fce2a72079c9011b622342052c4f3197d02663f1853c80930504267403d80920a7401e8161014a03bc23d808f092e1cfc34c8e51136901260ce80990cce0a7401e80ef08f6125c39b8dbf00920294047816111ca3aca024c049014b03cc052829d007a0584195809901de11ec9428497026e050439f826f0d3239445cf40f381f60296079829d007a058407780ff058a0292065c87b0a961c62052c47b092e1cdc6d58dbf0e6a0cac942813b201e032c118817903de029432485cb0b0d03fe14e803d01de058407980ff065611ec942849702821cfc34c8e5111ca2ea207fc03d01fe0c4c14e80ef08f6321207fc0f3053a00f40b0832b01de49b49428141033a239448a40f3853a00f40b0832b013203cc07f92ad04dd03fe07980ff053a00f4077847b092e17b439b8735051e2aec099c6af21e903fe14e803d01de284482240f381e60a7401e816101de03ec195847b250a) (ReplayFast.packedGroup 6 0x1140a981de82930524100803d008a265417b89e4840300f4022899505d20bd44d381c912b10526022803d132a47240a441118f5a40da036c045092601b40d140a58cc611fc01e82af16c101b605281110cc6080423f806d05160abe5f782918d223712145c06d007a2d82088c06d0222085e5428bda8223011403680a5022226d410b83fb008a3f945f8828b081e0a4429f887a8523125c39a873720be36fc84f865285172fc419784970e6a1dfc5f48f8717dd085e022811100da085c4da8475075a01147f28bf1161e2ac411880cb17d231845cf87b90d6a1dc48fd4201808a26d4036c06d014a0444145841d0cc601140608265064211fc01e8291040212641f28b6e84031cd439b8da11b7e08046c24291902629ea060c03d01822b0c4e18cb913b209f4445428b80da17b4022896d022f288408b827d21aa270a13ec3e513a1045e24c87371b7e402496989da80db044413e806d022e2a24132c47f1b16125a08bc04501f6362c24b8c79101a0992036c03d014a04441fd827d008a02bc036847f022d01b61fd80af00da36fc39b84971dda0ba44ca427d8bda085c022827794423b9c4bf426585d2269a12cc21901f5085e0528111042e11fc1fd80af022d085e05783fb008a288408bcff300d901ce4ca89df05d231844d3406d82ee05e408c809519d6041c036807302de004c73c8413022e0c2c1878f3a814b02945f680a51562085c052847f26d22f52021c0af0c1a072402e807306ce010c418424187e22f5211fcda1211a2e7a0aac15502e5085e0528213808a26d2101c3f1265107e61f88bfa83df103c77041df8eba261c1a290f70dfa2f4c84a4153808a054c97f40a58bda01144f180a5008a077c39f81ef0d3239444b141df808a1662052c5ed03be01144e58045094a02920f7c7450e6d077e02284e7014b077c022803d133a0ba417a89ad12ba4b4c03c81eb13fe401c14181c90149077e24d87371b5636c4022896c8333263c90b89b6822304445f381110331074690b8b68833300f490b8b60822317b40884165808a03ea0a9c31f12fd052637e83450646279a088c04501f60114087d21713b903ee01e899481af2f740918b5e8183259486a8992811b043c09a405da4c20cdc754801280873d740214045832a035c0228341091e064c07d803d018222240a9880d081e114c4a68a5d00ba493406e808d1d31030606b808f018201140c9805908f6044441f89f70cc638fc3fe854311e904460608193008a016423d80d7011e0444331849902921cdc6df8dab206e3f9c6e28ac8829311ec24c873f0d321cdc6df81ef1802394434e8178822303040c9825881af044407d8203008a0594331857f091e202408880d701f603540d280c1007a0c641a08149033242fc13b830f05aa0a020ccce8d254210d20a4c149022105960608193107e124c20181110182158c06b80fb01aa069401e8045092619f40b28cd91ada35c415390ae82cb18ec25b90aa8293035c07d80d5034a49f2088c0c1007a01140c984931f3a1d840a881490cc605945ac89f70222130a0b2c493080202fc01e91bb051505260c9804509263e7406080bf080620fc2b191bb033235b2094c6c917b5044617b89288183065407d80450182080c44440c18326011402c80fb007a077c18c80c107e604a433181490222023a0a4c66307c611d41a0848f060209f2094c03d01f6064c02280c103be124c094852f1cce364419c41118ffa305a060c03d0632077c0c9804500b211ec1a0848f01f6030404781650cc609940e881110ec248c48fe8e8f05ce187430b80f50292084c86c8171261203fc3f58ffd00b6416463d8c7d1116291a0a4c04501f6064c8fe8e8f1d7e023c01e8e4906ca0b7c2a8823f01ba16bc02d90590e7a07e2088c03d01f6064c0228319018205941328663011e077c02c847b08ea0d04247849302a2052408890bb22de42fc1738ae906223e742df8241042e001c0ed820b045207e651e81f90931099633184750682123c85585a90aee16842d282fd0ec248c48fe8e8f1cc20f6c9328c7500b63924307822709f905960c9849308cd030601e8319008a0d04247819301f6124c06081290cc609943b080d501ae069416e8e8b1d1a4d2c85f87e90426409c93e412981820c641a0848f05221d8406a80d7034a0b7431d8e8b1c0637fc109841302ca3a3a060c475091e42ac06084b7106204a421a843306ca10442604129825205ac40341df808a0d040c980fb007a0c640ef83e3059227bc18982af0ec248c48fe866306510abe01e80fb0326011402c847b0682123c0a8814f029242ec07f841102de198c8b7862905fa085c29f874918f60aba194c2e71d1e3afa189c03d01f6064c02281df059227bc1f1831908ea0d042478663060309943b080d501ae069416e8e8b2696350c89542c983be0f8c01e83190326011402c80fb0682123c855827d059215ec2bb85a106f60d6c17ec47502a2053c0a480ff1cc247cc44242c9832627ba13ec48f101227ba0efc19300b211ec13e82c903bd084e86c8dfe83bf023c022819309321cfc34c891903be183410942e7a2de49347c542c9808a09f401e83190326016423d80fb08ea0d0424782c90cc609943b080d501ae069424c87371b7e05e404a82dd22563a2c9a590d885bb11d4219843508260d9c403426582a2))) (q (q (ReplayFast.packedGroup 6 0x26e04d849b07e226f417b899c81371cdc6d5809b1b8a263a04dc73f0d3209e472881d8808f011c07790450e6e09cc0064047808e0aa404d829103b22d3c19283b6852311fc14842a9832626d417b8994808f003402381998ea603ba023c29b0676064c00680e50332011c2ad80b707f6076c32886531c663afc03c8ceb074e19840718c5a833311fc24b87371b563714051c1d906560eda04dc3210551011e023898f03321ff440689b8808f011c1f282f71325011e24d87370e7236fc6d5871102ee05e401482790f5e264c05182fb0136192c324899707720ec440686371332011c23d840d1e010abe23e889285530bdc1db429b892609f60ce867884f3374439b42598ab61f140de80b71e350936245840f207a0534124c15701fd090623a8e60842711d473a41ff866e3f5a0edc3fb0f5507562558a60837b19440ea41a981662bf20b0c47f1889045e0ec8af48197090c06540ef853a03ba08ac1150b8503ce05881a8808b0a740b040279b9a179a006c0cb001a01140138241022e06f44b6847f007a03cc24c87371b7e36ac81b864911a2173c2bc41bd8196009c5604117808a032c1208027022e11fc0de82130e6e36fc81b8590837b032c022800d004e090408b847f007a23645638a8f0fc20fdc99593250932150439a87371b7e36ac0bc81770c92371404e809702360a846c381ff0cce06f208bc96b114247644ba40f391ae23641f98abc804f009c0658abe804f09040138475008a032c0798059081e25b423f8af081e7076c12083ad001a0114065803d022e0924079866b08f600f43b98aeb11162a62124d0450e6e36ac6df803d0926163c1f88405264a05e429f809524ca47745484117822e25920edc027001a090423a80cb03b601643338727049212641f988da84934c3439b41db801a009c1208493208a1cdc6d58dbf08ea05e43258db5012a14fc236866f247d05967cb835281e7411439b8dab08fe192c32484cb0e322b5a065c03d0482032c07989251fce1af43be8b6f1b8a305a079c0cb02ca00340ed866f01e5076e006866f04820594065847f124e28b499340cb82ca090423f803d13a6032c49e847f13a6125c39b8dab0b81032e0b28241004e0034337847f26d243544e9892f03b601640658667128d076e23a930d0e6e28b424c4047808e0e7a0b2c241008a076c0b285cf1c3222ba0edc1db049219ac00641db8482011412688b5139a076c500424d801a19bc124c04513c60904022824920f222aa124c3f10551076e1f987b0804f076c0138acc83ff3684197902506061bc20edc027242e07fa0dec24d049106ee1d180c70d1d009e0138241008a24d44ee847f1fe20fcc6074135a42e23f2013c045007a009c09a888f132104d609a8027804e0904022803d037611fc09181bc8377485c45241238246085a09ac3f3113103ce60a847f1081009e013866f0019009e90b824101e60964102800d068618bc01e866705fe1bb4366849306920d1c013813502e2334c682879d1a7a325c0dd8d40826b124c11682230a36325c31f813503b60dc401d927483b7107c0b59104826b21e45ba85370622076c13c81731c3a04d213cc14d02b20a6a0edc009171a0a6a013c03d04b23924013817100ee3f6c20f4027801a00f4120804501e609641a383490cce124c013851b0a2e325c31f86ad03b610e4004803904f24a6c8be88a511f23174482427984f22cf41878ddb050109e614d8ef8804f003401e824104b20d1c1a482050456009c2f5925d04f2190c00284b10a6e0b6413e8e7c804f00f4724800d0c5e0d0c24982ff004e0eb420380bf195d009e01e8e490dda1c24013428b9c1a31f2013cd2b190634f4013839506c109f643c85eb24ba137c3218009249a3be212cc03d008a0904006866704b209f49618d05204e081c10a8ca11a2a34f412584f9202634fa13ec1d31ea231fa079c03d00b211ec82287371b563fd407942599e3222ec4208a2484830674006421788fe1adc24b4213a0b612641f688de840327a4052899c83af19242ea8bf6825314c42ba86e70eb103ee5488faf1599033e5c48faf1881030601681a70d961342052c7bd2089028e7b4899e80db09045f6400d801a030410b404396ca075c5a7400d808a124c0d180fb0182010c052806d018203ec061800d0146403a006c06d0182010c07d800d08ea0fec06180cf01a206945f890250d8236fc0bc80950f020d9c00984131b69003607d80c1008a18c403680c3001a271c094400d807a030403680c302a62db40218663196e003490b864917f21dc43fe8da117e6061c36b83271741003602180c1007a00345464153865e403a094c47f03b23fa489e40a3865e0cac58b40438182011431880430d42126439b8dbf0251010e060806d0186028c0608bed02a603ec06080450c6201b4061803d16c2485c5f3824124e21264100832706561cdc54f8a791b5637140a580cf01a22ae405a81a50085080606080450c624c9a0efc1d923b62c420a9c0fb01822fb406080450c6201b40618241264e49c41978aba81f7084c060c0450926068c03680c324d203ec0a98045018225b208bc7fd12ed030602281170cc6030208bc045022d052613e89c481f701140a480fb03be1bf46df91db13ba11d412c930d13bd077e0228e5112fd052e0a58e7882a701144b6814902ca) (ReplayFast.packedGroup 6 0x4ca200ac0f1000304e40e78073008600f418b80150002077c6ce808e808708fc09c81cf0086023c2bf866300e6003400a8001046a3eac6ce8f8f060e053c2ad8b89001a1f7c23d808f208a217439b8dab0c920bc42e3819916ae0bec9108a1e829f00343ef847b029e240c61b8b7e829f00343ef847b05e2053c5a98c3711f1053e00687df08f6023c91088fd05f630dc50d4043808e04e40e7800d0fbe11ec10c833f0cc615fc11a8fab1f1e010c0a788a5133e30dc822885d13261cdc4cb8475245632cc92c8de705e20f7c42c898c829f0c843df814e8087086400681390cc61f7c23d8001039e01cc47d898f16d6010c82288590e6e36ac42e864b0c922d8c29f85c7186e48ac6ea821716be095421b4219839e076411f82191086265210cc1cf11f9053e45283b7120504e6039849304320cfc09c803d22760c5c0ed81df091e19f45809135095e201c0a7816b0fa62eda0edc31717720ab41478eff230238da09cc047001a08fc0e787df043204e40ed8e4d063a09643e78b5484b301cc70a423f839e01cc5b04219808e073c04781da840703cc0439242840336d40bc846d18c507e6061909a83bf011c0edc0731c75075e000800c839f01cc00a81b3801a000410c8058833303548a481a5095e02e41a64073808e01ca0aad22103d6177204dd2611d52155c11a831512163792039c00d062a01cc3ef847b0135043e11a8554819b1f7c23d83150137341c24b40838fbe0032039c195001a01cc0418667008e000402c847b186e076405287fd062a19ac19a849313122c945a48b3707ee126499287350e6e14fc6d08dbf211a05e458480951fc6052c1b3836504c20c3c11c8e6905be48a2041c04711d901ce0068073008e000402c847b01060fdc6fd84990a7e1cdc6df8dab02f205dc32480950232171c04d8667265626543f3907113ca4cac4ac82f3134d026e99587fd0cce2792041c0470002016423d8073186e19ac041895513ae126439b8dbf1b5605e40bb864b0c92025408c853f0b8e026c57d899c8137011c249829d248a0802041c9ef0d3501ce023866b00e622bc023879b0e3901ce023893a80db388463e405d9b421dfc76f818704d23f12023c19d002b003404d8155008e0664057810f019a01cc23f80cb01ca01b424c87371b7e36ac0eb838103f248ac6ea86491e720c1c12b85c70f22425c02e801510ae099200ac47f09321cdc6d586491b7e05dc39a885116c62e841508327002a04f4378927101061a7a02ec60d00ba17140e781b283af11fc24c873703ae2b145b641d7846a11fc24c82af15e61cda0aac10f001a026c066807308fe055435084990e6e36ac6ea8317160642140eb8b6882ab011c04d800d0cc6043c11a80cd00e611fc37584990e6e37541828317055e2db2087c047001a026c066807308fe043c0cc824d0e6e0962071c1d9242e2c4204dc09b04060334039847f001a03940ed82590e6a1cdc6df81df065606ac38e8bec81370034023807302fa080c04d8475019a11fc1338bf104ee1cd40718155047d09de304807282ab183423a80b70e6a1cdc6d08dbf1b5636d40bb864908d211b43c881190b8e21bc1b283670c86055403c933084cf124c327867a84b301b424c40e38e6e4c345f4409b816e156c1fd809b1c66189467583a701c505560a5817302aa04dc0098e690306030c04941f983f22da2101c0cd00e611fc00686eb09321cd439b8da10e3e043c5ed8bd517ce0d7c42b8b61062e03bc205908d1a66108c5388b9e821f01cc23f80cd0dd61264087873682930c848228d8b14f5049e0ec9217167103362f68072813711d405b855b263e1942039c09b029200340668193040601cc4ee9217132a1d0409388e880e700340c98047097e093439b849908f6144c1c08072849b11d405780b71b7e36ac6ea922b1b6a095c20987911cb23e247144203829200340668193008e080c4e889e313ba39742a39337132a36b42898c79062e15f404a91090f81080e4e889e314de151c84293370ef6117c2898c790d2e0eec705817706ba12dc8434149801a033402381490333156c05b83fb04b21a0c312851d14fa33aa0a4c0cd001a064c02386630a26052424c87371baa0c5c6c58994821f36fc0bb81191b56003491586491c424282066c199019a064c4da80470406099c23d8c7901de0934087899484cf25fc25f87928407080c65c897f12f6278a101c97f13c60fac3c941f990ae2fda0ccc0470cc603360c982771369028e6048b17064a2ea204dc1931369011e0238c17008e028c0ce809b03f22f5413380e50199028e0518047182d028e0cc80a3008e06740fcc2f717a90666023809b83262712023c19d0332064c04d8d93008e2fbc0fc8203001a064c6c98b990e5a125a0fcc1f918a5011e0cc80470536026c00682351036030c0c98d93092e1cd46d0818706422fba13cc659079906660c989e50137067404d829b008e124c0cc867c84cb203c6658b4e833311fc24b87371b56003411a82c11036030c9348dc516c1026e0ce8e150536003402381930582265414d819d008e064c4da87fd05d23bac4ef4047833a00340cc804717de011c5c48265008e026c0c9899e81370a6c04d819305d226ba04dc193242e27ac406821913e5011e023809b053a1c0204dc04701ca064c04d85ed052207645b4880f0e39)) (q (ReplayFast.packedGroup 6 0x27c0508a0683f306fc18b8dbd14663bfa0e7c317242a1f6c6338515052606d20e4c00114a5056e06a80cb8002064c10481bd033e073c07280cb02b6208c5c7899b16b6120c42d884b211a2a5c16b81170d8201e482e8e311b56375491590850c92095c7c481c116f6171c84b80af00320aec20c801282b70004104815b067e064c0cf80cb219a06f40e4823505ae0ba403c89ab178e058490b91c917861b0484e8185119e030c09b908504fe05cc5d981ed1791072600082e91356216c554415b800203940cf81bd0326056c12180cb03920584174924b1076212a0e4c00105d226aa065c001033e032c5c2415b8002442c97f897315c22a0c3f68ea2819700040e7819f037a064c10482130392032c17a91c914c6256c0ad86c1090607e2065c00103b2216c06542138412073c0de8193033e0cec3068dc30002442c4c28b3b0906485c59a82f5239228543608079213a061446780c3026e421417082e302e62c8c18781f1179108260cf81bd0403163c33d41d980022b420dec19f037a075e0008c4c837b011c33181ce828700041748bba808f067c02381b3242e029e0008c3c808f067c33d8001014e067c0238143172e0bd45364143800206cc0368651037a050c17a8a628287487c02e80010326032c00081430252075c5414143a0ae47dc865406d8002309a023c001033e064c24881cf00f23efc312851d1bf201b40238bcf00f2064c0cf8143039d011e1fd814b24be011c10980f5082203fa036c00100da302a053c1cf033e00040c981d905ae000462881930366029c0ef8001032643540eb89e083bf000459640a7800221dc4f080a714a50766000807903b22f3c0a1c00113f6050c0ef92131f6617bc10085c70c86147433d42018002192417488cf1355077e0008b8f1336467c5ad41d980023144000807913f60eb40a181b32426195c7d985690bde1edc9068fbf0c4a14746fc86430b8e38843248c7d119e27220ebc00123920bd43608a0902b6030c0b1412989020c8c7a290d51b421dfc8dc902520a63f142fd843f0e2a021409441cf8002073c0cf8c4e839f0bdc0cf81b380022e120ccc001189d058e3ec909a82a7094476b858c829f173c2e68996819f0c841a286fd1b56033a0a4c5850b8e18cc7318d7a8273323409c8d6b0726355a09cc3972595049e0008c128247091c76f41118b9a173c50f40f1800224e2077d08f0031038e31b8d3c81ab00045f540cd89061c4a065c2f512b5029600089e0811f15fc19f81eb0f6e4a2c140861d04761fa43f1408386461f2a040c1eb23f101ce000808080bb00045dd402580020092023c07103e248ea01ec48326b900964358aa8802b315449f83f5183100366288001802a000401e8317046a011c006833d218a00948328da503623784142805b2246035429f90c3046a0c5c8ba87cd04b50096000803d002a00dc02e400d8002011c01e8015006e38ea000c047001a00046588024801b01cc0064025804a2d82000c001004a2e2a039c0cd00290176000903080930de422b4011846a0cdc71a81b1066e00446f040458db2079a021c15105c5005600a808f004b011c0d94015808e00944bf8025002a00343ef8043065a1e1c022866f13c901164da832d0d85010e0658025802a163c00687df004a010c0ec8045065e01249ac8b18808b076400080450ffa19bc5a64043a4da009600687df002a124c01281d90ffa1db447a4025801a1f7c012841d002a0cac02e804300e619bc3c48149123101ce23f8768809311fc39a87370efe06ac6d586570caa21ec32485fb0bee14ac2e98754808b00043df8b16808700343ef832b02c5009600a8043008a01243df80e3001a0cbc3ef866f004901260008126808b49b4021c04303b2485c4774043926a010c006832f0fbe411402487350e6e403c94292f71c8a04ec2fd85f704d20294394404388fe0004167803d062e03bc7f49045211a1cdc87a8914804b1e1c0ec8123166d005600a89e3010611ec0228043004a0fdc24984990e6e36fc6d5817702f2046404a8649248e192a022c083004a0054039804518e6032e00089e680e7009400a807318e60764052898080e711ec1fb800113da215c4d040438002009400a820918e61f744be40258002005445988a3116e31bc1f888aa802b005402280ef004a4d3c6d08735208900560218b2f010600940398043002a0eb41fb832f03b211fc24c8e4324e2391c39a8737018e03142b58da1237210fc38a83a31b7e05dc3c48dd280e7010c0008015004a2d2c0398b3900022d2c1fb847f09321cdc6df93250a7e11d4249820080e707641fb847f10ad010e012934f0d8e1e140398fc50192367c8bc86c1002a1a6c1f985710ae6032c00687df0bee2dc46d5832b075a19243258789008501ce039800118a901ce995802591da020c02e893b065611fc6dc856f104e1e0c643878900490176000893e802b005402e80730fba2c7a039c47f00022c9c0888b4a80bb075c000934f0d7e032436086c71b561e1499580590d3630ec5be886d1b3e3f1406585f70bf615c4324864b0087174c3a78b9a802b11fc00a88f3266e23aa00ac47f0086075c49b80010196005449785f30f3236e46438783004b054c09f8834802b075c49b832b002a11fc021919f004a2444198805d0f45010e0008933266e251a00ac015107e) (ReplayFast.packedGroup 6 0x94402c80f103ae060c08782f9047e055416e410f81e2081417382bb022e4764064850b22620b3c66186c1253636fc6d5922b1f0605dc0bc8649239a3c8c08c8095021d060e1028526821f46cc1b940e18136039c0ce811b06620654101865d0ad203c433581d70cce081406f83111d7a46ac661850b041e08fc15d827123921b8a04dc0e7033a03c408d866b03ae199c1988195040a080c18a82350306043c2c1865901c2026c8df8403039e39b469a8547067903862c18235062a0384260855d09be10140e78820821f0cc40874183862a47b42cf84d307ad046e006811b032a02940f881cd0cde080c0ce80f10306070c08b41f1833a03c40eb81cd22f2077a0e6c20704060abc0738205033a03c417c821923ce01640aad1c9225d039e073811f823e05540ef41c3868219bc0b2823e82ab00340ce80f1032a070c337815503ad070e00681950406067407880a503072b9436081b31b5637140cc4155a2f2029208fc00d0237065413a80a481cf039c0ca81c90cd6075c0ce80f102364764036411b862a37740528155033a08d408d80591baa1b04846805c82370cd410183150916154c57b835881cf0654052822f242e19ac0eb819d01e2476414b83350cce0c540f8805901ce44c43608dab1b8a070c12c40e78906485c8ec8341047e173c6e291390ee21ddc3bc877b023e046c6d0870f0d261a5434b8179012e073428483f50c7209840c180c701ce19fc11c839e84c30fd409f84410cfe0e6411cc707099a0d8a0e1c32b0192070c89841f1852e06543338203033a03c418a848b101a0d2c043856704ca0c0c1b9832703e207cc064855d1ca63312117c2030365070e3608dbf1b5648ac0bc864b0386025429f8261045e08e416f826c852f199c101805d03660bb40cc4203833a0c1a06ec20301b906a60ce80f082cb20e40b240b38c92192c2e3853f0fa63dfc08c8f6b1289024e8ed8dd70c99017e02f81a106e5017e1b9805f032e299a02fc0cf196d00de0cf81a9067e44ec5b9823504fe0e0418b82c1012602cc02f876103ae00dc06a80a5046e01b2043c1590c320a5c7528086804b00941994311886e0292048c091062110de06481de81a70654069442385ee0662069c0d30f9e0f7a1ebd09918d90e5e947839707ae322a20fc4ab20f510666a485951aa110366a285931a8d04460888a5f0baa289a203c549170d0fde1f9889683cb13b40f243f38fea00fc982415d8a2a05721f8cb7f05d22ed21f6c2c9065a0bb416b43eb8592485c18943e5806a3a721ebc38b19210e5e1cb8c2487631a8c7ba43a99a36349c2208ce6871f0cec68f4299860a41f2123c5f5147108de36292a2815b0d4c123832b05c1024e11b80ad01260ea414c42eb8906239a16dd2130caa13ac95b834521ba174c37e852b0d0236fc6da874d02f210242a783b10de904ce09981e280d301a46414295990634bc1c78d3c82670a3c37d81330df90a1e14d81b9057507e619482eb057506de25381b6829f053c53340db80b6036a0e7ce8303ad06b60fc81bf039e1eec05682871c71023e14a81ad011e19e214ac741052a0f7c1479181028e0a6c7498345212a437419e86fd0b8e14fc1fd80af1b7e397c0bc82bf012a463a14ac2fb07be064c19b82db0dae15fc04780cb052a39ec13b828f0906460472f8f451b42061c0c280c3026e206c793830909c6433a16dc2fb03260cdc1eb8147051e099c16d827687af064c0d683e507ae07ac41b8f44851b1a3414643e585ce0bdc16e43df860e0f660cc80d505ee06ca1ebc21905ee0aba183c07301e1071e0e38ce281670c5c18890db0f9a02cc18343cd865a0bcc16b43bf821a404a183c30723450eee14882fb05350ee61bd8df9267d0ede0ce80d4874f0bfc846832c84f7056421c827b22be479a1d1c0b70ab60fec1ed43a1806a0dc21cec52b0f490006000910a835b00040d64395800239ba1bcc001142d0dce00087a886c3000490243558002492a1a9c00121990d460009114869b00043f6434980022a0a1a3c00113090d060008804867b000461c433980022c12199c00116b50cb60008ba2865300045e64327800230ba192c00117850c4e0008bf48607000459a430180022b8217fc00117f90bf600089d485cf00044cd42e1800226ea16ec00113f10b660008be085af000460242d580022a5a167c00116f50b260008b66857700045ca42af80022e5a156c00112e50aa60008ab6853b000456c429b80022b9a14ac00114c50a4e0008a228523000450442778002256a134c001147d099e0008a6c84cb000452d4259800229aa12bc00110ed09560008b22848f000458a423f80022d1210cc00118d1081e0008b46839b000458d41c1865e121414f87830d82414c0c285ef0399055600881551f823772068d2791e6102f610a820f1a0100e669482071a2100460089221007202f41688219060e07ac19b84f3245e147a05ec0110072488410c8307220d021e2b38b3c80734884008802103620a5c2d2910680431564920401180220c1c3d08021208e2192010c0f90f4100463d08087244208d419b8021002209744148039036202f490d8b72802315640084021a4421e840f58235066e07040688021052a0c420e0c08726ca2eb4739920b0c06070476484d3044d086611a92391b99085e2298edb08a9084e30d914a8413)))) (q (q (q (ReplayFast.packedGroup 6 0xc0a08bc345212a1bec37e86e11b7e09c40bb82a7022d000e145806f058a075c0c9800102b6000c97f80c480074a8c42d86fd000609cc180428b83ae01bc16287cf0582032c3a0828b01490b063e781a28577064c07841afa1863622030c061193606ba15bc4a1024d0ad619092a321ba1bf429f8dbf02f2025412583db1cb23412158cc83042634aa157cd3d1a56083469741b588460352077c1b501dd00460e4801103b10a862159234827704ec1ed429f8546336a14bccc9198e08646664295994a0834653423b847608d405d4247848e28dc2fe8a7285272d7452b4031a31601ec1f2802f21b200c2083c0ed020e03c2025c4ed009609ac3994291890e389a137c00506e1073e706822282430c840c982fc819b09bc6b340ab834203c2042cf0d1dca40ac6f8401b89060c847b481cf019a102c3b8877b024221146d081ab0d2e422c0c38179010a006c1d780aa8517216c0018ace850f0aa4180829b02360ab213bc2a90602369c156426986a209dc134427985de017213bc351079909d60fd8d6a84df1f946bf407f80fe07ec465426d88ca317c7af835684cf359c6b882071ab509962388f9083a3121c0e88f7c84c32c1c6a9407f8a1a01fa12cc3e900fd08fe1fa807e84730e4c03f4233872201fa117c38d00fd08661c5807e84270e2403f420d870e01fa103c38500fd080e287807e83f7142403f412990b604a20edc1db1ac106f61a181bc81a3190406841e580de3042065c3430195012e02581e481474bc405141d5897207520fcc4d7074107c6245821283df1d9497d813883c3135c74a41d188e2121c230840f260a14042188e1b000a0072034c07f00d238f414a406f8cca01ba0e3c1d117ed01be3058ded0aca07840e3806f0cce20341f541e183260294190806f1b7606ca0e3c1c700de199c0f783eb03c2071c0f7921705d20c920f0c06f0365071e0378c61038e0d540e3806f1ca21bf48e481b2838f199c06a406f8cca0c1c333866501aa19943318667032601bc2be888d015a075c97f81df05a60762037c665060e122c03782131c1616040fd8e250982182c0e38e0d0c8601fc26b81f100d1071e037848b0426382c2c081fb1c4a1304305833f1a2604b43218b7309b22be203acea5081e1812037c665060e122c30581c700ea0c1415a866100de190a0e3c12d02622234332860b038e0f2c0f081c9041a07c60b684c483c322341e5866500fe182c28d807906e201a47978ce500b9071e32182b70ed6071c03c813880eb2234332866300fe182c20280750c860adc3b581c700f20a2c11441c79f9e1cf40e440758cca198c20283ff07c622340eb807f0916199c30583cb0c8201bc330830b061a4b549558075038e148c27b845702da01a20e3c50700fe145c0e380791e5201a429f859d1e5e1d8c672869906723944196406f911a0f2c3328663080a344c245865f04f23af42798e9f08da4cc429d806f0562088a0a6c40f19463a940a680fe83b733d42208d7a819325640648a12839f10942e687210eee19220c2c5b1030a24ea0e6cfe108dd070e45488b505ee22920c2cd37030a10320dcc6f90ca60f7422a83a51ca90626223844d07a1061669b85950b2e352a0c1c189127904e609c807e82f71d941dc415587ce01fa080cc3321b503f6110852680eb388479c83c11c4d01be03a806f01fa04043a540d3863a0c7c19980d3022d04fe0c983068277396412f4127872e01fa091cc7d00fd031e1af807e818b0ab404d82e1018a0c1c01b87411b5e3812062c2ad01360b841698346804b01cc137809b05aa03140ca8073004a026c148402584ee0a4c83c81d70cd619bc133832f03c20092062c1b90365009612180c7050e0bcc0129077066206e432580c5080d031e1498259054605ec6e240c58cd60abc0ca82e7065e3f9c6d681230d6901fe062807f17a903160d0812680ff049c0cf80c51832049c0cb813b182e01fc18f83450dfa27140638059027e2cfc607413f853e049a063c07f018e120c01e87970ff504ee332812680ff01fc58c40c7818e049c3348c1482370d1437d81ab05ee1bf46df8da105d6369a03fc127018e19a40aa817d00fe090c08d407f957e055409380c7067e19a40c180e5027e04ec02c818525461bec6d0908d0cca305c03f82f716e10616190913b222242340ed8baa8277049c95186fd053e049c3328c170dfa36ac7b48c0e818f3064062c1831de6049c0638bab05e2305c062866d1829031e09d80c716dd04ee18b83232159031e12180c502760c8c0939217242604fc06388611836272c238848513523f140e080590bee0b6a063c12705ee19b460b40c5827e04ec49289c506460d1437e8dab1b7e1bec0d5877f1b42121484d818520a63f1406380c50ada15ac0bc81770c96192404e81090a8a1dd20c1c13b124905560938197138904fe0cb81268277067c093411b938a046c60a4115822a3a6208fcf3925d5046e42d8abe821f216c001407f833e090c4e280590007120c1908da70e560d1487b90dd212a1bec37e85411b4206ac6df818502f204fc09d807f0052000c34f868b0d0e00f411986f30dba1bd42db82a10db5039e1b7933906d9038619f8fbc803b1624270801d08560e941b74081866e020204dc11f0136039c101866703660be40fc409b832a039c101819d0236199c335809b01c2) (ReplayFast.packedGroup 6 0x7ce08881070b1a318433c411182b2041c0238c61032e4c3c1ab819f042606840f9805500f60f9408841f3984207cc088c2670222084665b82fb00bd07ce6e481f91dfa00d48e6829700f63e6c37c92e10e7a07cc06488bb242e231a0f9c3370a65041e0ac8e811c1a056408382e2826703b446241079c1a1884225844506fe386c09981390c3e3184083819f03e60f4c9b241f398c2187c083819f01da08ac2eb4133888a188470d837f0896187c63081b90266041e08381ed8cf2067404d92e08373149c0908dde8267127c02385ab0266001495c805a8267056421987f503c2135c1e981b8808f05640238487094204cc23081f31efa18643108f5f1c36001460e8147803a04e2099c047094206840f68487032e31840ac856724f20a3c4468677047a05c476c821106ae115c18b82b308da10546f987050ce20a84254814702ce02fc1258dc9052e12ec657824d01d204cc681424d852a32b2125d0511d1108f602384a102b205cc3b5823d027107b60cf804798c207b412580470acd092e406827c83db0c1c1268c6102b2092c0ac81ed08ad0936630856683db05647be84630c32103c1838e8b238e07b4218424b9d0232ec0b9423d847a383433882e2847b19c422b4213833e05c47cf82bf060a4cec68b4211851e07cc0ac901b1dfe067c13d933b24ce0b8a0f9c48702b204c47be8e812035047e309828f02b2047c09881d0823f499c08f81710942016a0f6c1710245079612f88da837b4944090822483172484178891482cb1c5c09085268203028404f8ac0801b0684080800d00da0c1c0d9825702ca19bc0cc410180da19a40be818a80db0ff41fd806d21aa0ff408081d8820b076486a806c82030ff404d80d502020ff404d801107fa09e2080c10107fa0722081c235168209fa080c1010206168c1fd825f1c4204142d3824b02eb38341154101820a04040de83fb0a3a3efc7108122820307941fe867907fa04040f281bd020600840f6813102e907b6080815b09163b747be861b0c2a3a340b592d901dd07961fe809a837b041470685af0455064e0ca81878022035207ac0f503e61d220bbc3732271040603480f10cc603e603983731a9901a633181e500360fec0de866b1c96000c03480f904d101a600d81e507f6040497d80688203041400d40f980f205ec091401b849a03940f28193047a093c335866304260404182830904e215fc14082850b62477c10e80f9042249d414d801b0539040611e82710afe16c419f8e7b03ca064c0de866b049e084c0b08211030e36fc6d58f7b02ee192418781190b8e3e3c1408285057e04040e291de830f0d4c2bf866b0d82061c061826910360a0c187821d03da0a22138c66b049e09a406a82710d7a1df40cc82f11ed20c92138c19303ca093c03c817702f2046404a8ceb1d8a05ca11ec23d049f19ac001423d833a198c0f281930426058429f826900f208441a9823c84230c4c17f82d704220cb20dec19d03ca064c2c78003037a0cb4170831305fe1804164424d8326093404d81e50cc6093c01b821302c2026c056826900f2419c0df88cf0b56366c7da90ea84ab383463d424f81960fb2126c09b0005092e2d38105024508c61a1800283cb19ac0f2421386f20b820f2c0d5000606d4178805c836b01bc0cc41ad81e2037c1888cc4832706540c9866307bd01ae03581211d9505462398ed2828f35b46ac82071ac504fe11f8259185104ce1258ac0824304cc0908d30826704cc09f84a101e104fe082813f1c1a135c094413f8a32146c2538cbe826f356c6b38213192504ce28c80e507c104960928d5482530ac469741259902084c69641218242135c6954121840e135c2538d2f07c63b6402d4117894e021e043800f1c35042e09c83db1be214d45ba4045894613bc022876681bb128409c40d397da311c569812918a902de52c8a5105263f4a053ce911eea1982048c09108dd021e2548365075501ae2d2852680b734ac69882391905011e446827c80230044001800d03b20c8c35d80f10326000c0068047064602947a287d90efe3ecc2f783231e8a36848dc8137051e3c847aa81df060a455c728404786461aec07882570366032c0c980a502ca31840cc40118022000c006813f03660c8c6dd40118006003405281330006029400680110366485c90980a71f8a11d402d81df072a47dc6d1905723f6011c078405b801a42e417a81c88023090c02d81df00221d0417a81b280b7000c00691f720ae05dc32485c702320a9c3c581b280070b1400180d500b601ac0788193010e023c0ef82d307b1023e0008199011e00a40ec408f84aa3a4c1a440878006035403580f103ca032c0a380370cfa016c1dd808f02421534127406b800603941ef405b80b60c1c00183d880b70354001819300b607940658037028e19f41fd81d9056a029202dc0d50006016c33e80b707f634642ad83a30f8a194c272838f05be15ec00c806b010e032a035c1ad00d5016e001819903b2064c06a800100060b140ef80298462394437e81b50051006e00d8300805336fc6d586dd02ee05e43248f690052042c09285c90519000e00180d4808736ac8428db105b2093415440038cc6075c00180f1060e0a2c306833b20f247640d192012156054402180c30ad213fc30381dd00b6045c18f80d30692095490b855d01ba)) (q (ReplayFast.packedGroup 6 0x6e42de409380de02b429f80e5081211b420784150126277432587770e4236b425680950232056c1ae8f3905420afc0a78420812702b420789dd00de011c05780d50a7e11642b189b5034612b43e1809321ba04644c9878b1819068e45a84ad01260bc408c88a50f16229a08ec1f101bd027640586ba80df068c057853f035e01bc0da811f012f0cbc0728dad095a192c3e18863012e02743b88be71b422f7c0d5811d204a14c40dd41b5865e4372037c1af00de02bc29f81a917e106be0d1806f008e02b4057853f035a27fc4e091d914ee276c86e831b10161e540ac84390c0e07dc2ae41ad815e02b44da853f064643720d1c0ad015e035429f819380de192c3be86991232078c95188b6808f030c0234051881e058a023c047034605bc072800d01963b640c84047835a068c0b78171015a035407281af1d4a3fb422b80c30b56064c2829279008e06cc02f91432022056c02881fd030633020d9cd711af208cc6ad4047a50e1cf415f8046835f06b428084f5030d06b60d1816f006a3e6c083c17f1ebe041a0d1c0e5034616ac09381af01c2103c1e881ad0e8d06be9378f9b03120f920d6c0e5000e0f9422381cc83530c8486e41a38b5604e20d0c0e5252d067e11f8a54833b00440dc8c648333106469c4197817e02246cd41959aee35bc10c8d648327140493c8148831f34bc69882071a55061e02d8d551aa608646ab405b80b6357c1068d6a80b7081c1198d608003016c00040dd81ba00020a8c1510001042e085800082ff4c3c0004085810a00020bcc357000105de132800082c73ba40004161852200020aec1d10001056e6f8800082ab3b9400041539b9e00020a1c3f30001039e073800082570fdc000411f83820002083c461000104169af800081f3486400040f18fea0002077d30500010396243800081c311c400040d5833e0002065c669000103162448000818719b400040bd8ce60002057c1a1000102b60cb8000814b0fe4000408f8cca0002040c49f000101ce24e800080db11cc00040698942000202ec0e10001010e0008471175d00fe25a8000806f129c1b84029827e00fc495401b856e0002008c5270242147a000c0010036061a000c001003619f400d8073002202b402e806901e201bc0ad802904e61bf41a280d4805301a401b80f100ba01bc0ad800103ae01cc01480c504ee0d24154834d02fe1fea01bc06901e20174037815b00e602b400081d70052031401b834905520d3418084830ff500de13981611f950046000801b0cfa006c039805d0002075c03480f100de00a400880cb05c20cb417f83eb211a010c36040298002075c0398db10ee2368401483a705c100a600081d700e60d4c97f40118036017403480f1006e0762000c01b0002020400840018cc6000200dc06903510006000801180d20edc07840018686004400040038d460532000c00106a201a4078806d0686017400d80a50262399429f81ae8003041400083430052000c1a8836100d203c4036801b00f204c46fa8cfd011e176c09385ab212e0572047c06901e201b400d8131015e0b0c6198f8f0256004a014c3430cf100061a1808103be02f403480f100da006c118841d00e600041a18029036a0bc404740bd80d203c4036801b017a04c4118841d00e600041a880790052122c2078d13049205ca014c07306860a1c01482f1033100a61a18029065102f611880a586860d82040c01100bb017403980a480bb01a4078808100da0354951805d0df61bf46d08dbf02c605e4061809519d60bbc0e4409b990608bc69740818402075a039c2bb00d3026c0ec8073036601a48eb819880d3020433780688137026c03440b58c960e74324408180d2026c0eb907903b101a606a807303660d0c07281a30326050a02dc41706ad011e513921714bd00fe0aa813f127500e605e8038804b03b40c2400d82b23184023802500b601a401f840f101a02d401f8401080a03c476381310cf2064c04d800d05ce0ab48eb82dc807f064c01f8173033a0464183817680d30564740805b004a011c3e88c6102a6115c3108069081e3df42318433085e020405ac06d0ce9020680a8401080a0d942d4801903ea3ca40d2830f061a4c5a034cc6100b6064c01f819d01f203c202dc4a1004900fe0d1867d00d219e2012c05b18c205640838457004a049c0dc85ab00d618842c680470fa2052c2078f7d261e118c235842f086600fc26b81e1003203bc44381f503da02d405d405b98c205640838457004a049c0dc85ab00d6163402387d1031e074c0ae8081032a19e42438357093e11b429e8309023e02341f2805a832b06840ca819d060e0dcc0d641d398c205640838457004a049c31081110a49063e0ac802502e5044626b805a804b05640838457008e1f44630802500f201dc0388111032e09b49878357042605c40d0846d082e004c0c781b903a607ac5c38bed05ee314a0f5c23f1c1d074e7428d7119b20a9c5c4418f83a6063c742805f1ae1063e0f582070432355c6bc8cdd1dfa3e6c4a1814f196e0a9c1ee80b10642063a0f5cd671ac218dc02f41d380d616ac0fa815c8223009403c80f10326041c0ac8457008e1f4408881d301be0c4466041d3810207ac2d281b1044a13941574111808e31840eb81b9047e3a140cc4025822207cc0ce809b01e20c1c0e980251a09) (ReplayFast.packedGroup 6 0x1e9c9358a2e806f10e43d3926b146100b601b858f001601bc6958171015a03542d28da9005a002c0b780d501ca01dc905816700be114a03bc3db195e24ac69880e9194100b665e8cb51992333c666802d076613a410784c6806f0354000803680df00040b7800d1ab9019e69b85950b2635d202fc02f00ae0354000807a808f02ec05f808b02a9010622b84f501ca18fc0658190806f001c007807a80030004034805e800301a4038806f0082003403b816f02e202b405780d500ce002c01b817f08ae05e400081f906e23ce42c485ef0df2004c15f8095011202c403e819b1bb2011c70281c7123208fc69b4047801a02b405780d50dfa36ac023893b0326152407d40478dfe1a9437d877f01ee0054829804680fb196c08a403780e201dc0b781711c36057401b406f80820034038807702de039406180cb014a01bc02f8371094e386c0c8405f80160104024c16f01ca059c0d58452808301a40b8807701ce0034038820502de02b405780d5010a0124020805f010e344c012801300fa355466c8cf3030e042404689d9176a2a1c09e933b0182340a046cd6b1d0a38bc0fd850123fe032c614408780a2336406b808d07e1017e024813f02e201dc073805100820214005800d00e205bc057805f004a396c0c3405f8ace021c02f8cb7011b0bdc40a40878366337c67c8221043e343469282a305962d4a024c085001605c403b80e700a203544958049195e02fc73285671286356c1d98d7c809305c402880491aa9021606a8085010e030c49d4087810a01040618c28810b03542c780291a6101e69ad8fc480df0394070840f015e05c4817801f20922d42024c0790082031c1d68049017e23740548ca8809301e4006890f001601bc12f8049241501be0df88ff05d202ac48d40498112002c0cb825d11fe0c54174891a808309646984025804a13dc00f804120664ae2020c049004a13dc0208525001a002c0378ced1f4208d46fb406f81aa012401284f70082149400580e5039e071403780bf0176059c07f406f8016009427b804901aa0f6c1bf80ed186901267858024808304440b89196804b00948cb8040808f26d404e896c80830104012801f01ca06e40234041819600940068d13003e039402484f5032205bc0ab804102510126012801f01ca011e22b845102de10542f282bf1e7204a2020c0e5089219c415f8f3d01fe38a2012c00d01ca05ac22b84f50322032c0ce401f8006032c00f802501de010407c817f09ea05648ff404181ca13dc00691ff00e9009600180cb015a039406a817102d604c4752817f0a0200341bf82530386047c0c58948803f007c02881710271007e00f816f020d007e00f842d081e068c0728173089e0094020814d02ed00ce0708177000e2e4a012c40f003e10b40b980e502b208b440e820b085a05cc0ac80ad0006032c2e38a3d1016425200fc40f0346000c06580ad01de04140a1811902e2003470681750086082c4d19147023e2902001c40f01c20394001801f02e205ac0978ea502fe14040a781470ede04e4043812a803f103c0b180ef000603940a781770346001c00291bd0855000e20780e5000603bc0b1814f06ce05340d185011db2051a001c16b02fe0394752850102e2103c06a800b029e0dfc09c816106ca0f4c1d280190006376c012400b81ca06a4048800b081e0f44984400b815e002c04884df09a6137409c8171057e01bc02386770126341466a8b87003e052407186590331007e0678b6a801706a4057806f008e19dc00f8af70066002c05c80491d76115c0ad816f20c2049a024c0051da9002e0d480e50092002c20a812c809306a4072806d15ee02b406a8ebb08a2115c87f8415023a2992019c1a9015e0394036806f008e19dc00f8af7012202b406a805d1c26037c18580f3167a157404290ff00662de45328048810b06a4072846d078a3aec81784f7027100ce00f81a9017202bc03780470cee2bdc709830d060a056c020825a803f02140d480470ac2378c1d28537011a06a40368033000a02bc03780470cee094418c810b0cb6007a085c1b700ba38240c04033806640d4724810a830306dc0de8ef11cd61cf452b408d815e03940d4806d00de011c33b83a504a214dc18c81b7012202340c0925d0aa60cfc32d818d14ca115c76c8172831b34140db800f1c1206f47788e6b0e7a33545134085815e06a403780470cee024405680d51a260754042818d001e04740db806f008e004470d8f9b030d0476007855d023a2de20c6c0470352024404280af00de19dc0ea8d1314ca004c0c6855d15ee01220c6c04703520244042818108da035405d8f9b02b506060d480e5025b03fc0c64085825a060489a82bf0ac20e94042418d80de011c0728a6508a606ac0a78f9b027103fe0368dca812303940d4806d00de011c05780d509b619dc07f8ea70ace3a842f28d13062e10540d0816b02ae0ae40e58b790026063404840ff815e03940d4806f008e19dc26d840f029a186c7468d1315da03fc0a7815f028d06a60d480af17b6035405781a9123214fc3e141ad97b624641f78bec8353024c29f81a8812702b406a88af035a02b44f3809300de02b4057853f136a27943e182f721ba264c4468c0c81270394049806f008e053c0d181ab07a204e20d5c0e51ebe40ba0d1c17902de049a0a7c0e50022))) (q (q (ReplayFast.packedGroup 6 0x2b4093803502de05c4834807b043635ac66480550c4e107c61083710126188c27d85ef019601b406a807300660f445a8884f1e36060c4b082031fa628f2019c4271d0a0a0c0c14007815a003c0038127006a05bc1b7821b0196107a003c0d5001e3b3c7568007000a0f9427a84f909e63a6c06581ff01b201d4664402b801e035402c81ef030e01040b78171043613d429284d909aa465c681843504ce00ac1088a1c806308a410582e3048d0066031802f001e0354019805f030e027402c80c302de006405f936506de388403d84ab09c234148ac895f1d9a0114066401980be00cc06a8063030e02b404e82ab052e3ac406183650032060c2d88073036210441e9401980c600cc061802f00be061c0408eb1013a035400780ad05560f1c00c8071019605bc052823b006216c4039809508560522052c06300be00cc06a800f030e02047588059018600bc04e80ad05560f1c00c8055019605c40b780af052e25842f880730856052405286268033061c1b280cb01aa01ec0b8816f015e0a5c06a800f00b202b405580b70306006403985ba816f05bc0c3800f016e3b0c72081da816f12cc03982a081570a5c06a8153082200644b08183029217c431386230a0602966108f9f1fa61acc707401983fa006204ec0d5001e00cc02f818700b2018c01780c30b120dc479c84ab094e032c311816f02e2033467082bf008b0524022405f80c600bc02f92b90066063a02fc0630186003c065805f02e2019202fc06302de00cc06a800f00bd01d606a896125fa060a032c09320fd018e0198086807705ac03281a48067003c01980d5069d00ce007803301aa4d941be40338ab6003c74892fb0b61009605b8a2a801f039400680c3001e009403680a5019602b405e8001003e3ce403a80ab00760f1c05892b906e243fc00d84a70026018c019820b01aa0272055c075001e009405280c3017a007c79c800b04bd01d606a802500da0294056800b0186003c00080bd003e01d40658ed30df202ec92c8f3901da02aa060c0e5042d02ee00680e506e229940cd845480eb035401d92e125720dc478e801a804b003c03a8024815749d446d4075818602f4034801e804b0dac253836d000a386c0078e3d1dfa006a007c069001e030c03a80010082387c79780af004a0f0a03ac00102710146057801e801f014409880e1081e10bc072800f0fd601d2007c00f00a205fc0b68122801f014409880c301c2103c217889101ca3b6470d8139001e328c0528e8d0e461dba054c0e901d631c204ec09d147a268c95186fb14b2368424285b50192426a04ec8cb117a0bc445f409b81360bec17789128137247c17989068133082480e40958c4e13ec31183370dc9020e495893b046e22ba00ac0af0186023c06a8d31000202b402c8083002a278c000803517da035402c848112764d74597919f177a034c4d490b90bde498403d4083815a023c11f80d5002a22bc48c8481233e219c48688ed01062462049c4110b72054a033c0670329024676980db01d902361be837b094e09ba045ccf3043233d2042c0851951021e04d8d30810303840368f3e80fb32a46528207194d01de69e82331a5500ce7068ed9044d00a67068102804701a40058033010e01f4019806900ee01043a380231eb6388404385ab0c5e19041df820501aa00a46818173015a3a6c1628e2c80ef00cc04384d300ee16ac039808100d23b8c04586410abe12e429a846f01aa00a402c821b02da044c3d9408b806601f40434089994a08cc656403380d2022401980010ec900ce0198138811301a400592fa810f01a40c38c59003502166538219195901f62d5810d002101de2d586ce806701dc44d840f01ca0384237811706de3a54002803280ef38f41b58efd06da129c819812680df292c5ed82ef05f60bd45d88c2b16ee0b8c610863d1f3d017e1ad805880b7016c293816f0c7e0d6a02dc1210d9e013e0b7835a809b16ac1ed4041824a010464482071915012e0cf88c48083049411782391aa500b66908d7704d6333200cc01903620262015c2a5053d005e4408cf080030104016816f01aa0004024817f03f200d40b880ad00de33448348f390b120afc6738d21197a33fc08481a700560a8c26482150da222ec00b894e808b0a945c4404181aa0004016816f02e201040224049806a3c22022c03501ca01ec0af805703f216246788cd71ac21b4c6b34041805a05bc1ba817f03f2010467a821900d233ca020c02d02de0dd40bf81f909e2013c0b8843b06ee0b2c0ee870b0e1a1ac436c814503ce042422d402d80d200b201bc2cb059a33ea016c02d001601bc6958171000205bc05680d5087600346e480370466081c024804d00be0114025845700b60104703404b9e163d7c94380671aea1d5c025405f9a423c2c68d404d9aee3c2c6b24049999a3c2c663404584d60a0c57f40379a3a35bc66c8cf3150e332402684ed021209ac0f48144805b05bc072802d1e1613cc22b800d0cb218fc0c8402d806e05bc0168049001601bc6958001015a02bc06a843b00ee0b8c03e864f00be01141d98084808b348c6ba8cf71a9e013410782cb0c6a011203ec2e3010e06b403e8c2b05f6292a03ec3b500f9021e17180859c5e2a1c5df407d835a202c6e040778cb2376c0068e768093002c024403780de00040b7803680bf) (ReplayFast.packedGroup 6 0x35400380370026012c037816500220344090830b060a0c342598f7f1286016c133813701fa0f3c821405b80e63ce4964829907a20f24005841a8097006c00380d5002600dc1579349077a3ce449d806902de00040b88937057e250c066865900cd00de039800701aa01fc0098037001e0d0c03781650616383c0df8131097900de009808f00e6003c00980370096016c00d8e0d250201840538e9106360cec19f9111000e035449d8093005623c202dc00701aa24dc49d876502de076c0fd893c809701cc0a64037800e01fc01b800380d2000a01bc07f006e016c00a8f75055e3a2c213807301fe01a400d816f00961bbc038839a80ff023c009405b800e18f40dc403780d2001c03980d50026023c0dc865b0cb2091404c836706ca0e3c57b83b1024e016c00a8037082602b4025905d00e2300a025c0d5000e004c047893b00fe012c6b54037806e049a02dc0070372049c0b8805a813301cc07880a7030d019657b8fc2802702b4009800f0132001c06a893b115e047c49b919f021d004e00980d51491004e06a80ad115e01a4003807301aa026449d8065090a003c43388ed01364d6c82985ef16562434344801320be005435a80b31189004e06a8235001636dc68986f9002a02c44628b130025026e007800701aa0c8c47b893a80cb035405688af01aa026449a80d5001e24dc04d806501aa467c007890d066e0a3c23c409b81aa04d204cc0d5127d019600380d500c9025600380d51276216c457400f81aa003a049c0d5127902460038a548117001c0cf4089800e278a043c00715a502060038bbc80f7001c5974079800e314a03bc0af17b501d6003887c80df001c293406d800e3152032cc9d00f1018e85c80151479017e88b8c288043001c1ad80211c0e006a02dc0930c5101560458cf080a7023c4ff404f97de17d45cf404d800e004201fc0f9007e4b2437c4039818a4a3200ac039009e01a40038039040a005404785270099005605780070cee0054043404f804204a2026c021003501260038bec808b0354970403981aa08140229287007101160228049000200e601c804501b9012670687650415011670682051e1613dc02284d9255d011629280c30a4500ee003802c8073081401d8038808706247a74039840a00e412a403b9d5e030c796403981aa0122010c03b07c6008403b8015000e03540008d3d043234bc1728df902de39ac67282e3007100ee0348d308043035401d843b0e62001c02d401f81aa0f8c057800703f2135c00a801f1bbe00b4010403b8002016201cc913047e2f42019c63f037100b627b8010805707ec016401986420062013c0d500b1006659f811a801f02bc48c400780d2030c05780070032003c0bd4019803200cc093800f01aa008602780588033009c0198127006a032c007841f06e200840038033024e01c400c80cb001e189c0a582410ab6009c1e2803500da0354015933b238a04c41478039057a05bc610403980e610aa015c0070066032c007802b22b23b0c2818224806f05c40a9402b8042001c019812700e20064065800f0c4e052c120855b01ea05c40494021804e00cc09380350056001c06a80191c423bf41b784e1004245640808e0e8067001c28a80270032003c01b8f391c42032c75a80330486392409880651ce100ce00c80070a2a009c01b8f391c423ad406580ad043a00cc06a800f0b560544035803920723e846f080df01da00ec02c841100ca3b1c91185c70386028c24188cf0c9100e646d8e4901da371c8024037806600ac00380d50032088c2d5927504be00dc05080ad158201b4048403781aa49d40f24033804e003c06a805903f2032c0b7817100ca0d6a015c027000e0064018808504423adc01540319952329c1178c708057009c003800f01aa016400c8223044a07e4065816f02e201941638ca6804f003c012c1ef031d005e0448ca8800f003c01281ef004a001c00780d500b200640c38041009a05bc00b807d013200ac01382e304c20ea41da8037145d00ae27c82d10a49005e012804102e2061c00b84f90a4a13548cb84350422099a00bc025008205bc00c8187009a001c00780d500b2009c17182610136081c12c8017173a0bec5da4027803200940c3804d008205c40b784f50a4a134c657806e804b001c06a802b004a38840138031024e00d477e836f00f63414270805522b200e415288fd04b22dda018ce211dc63ab427c92ae804f035400c800f004e3b8c7678ead001200141f284f509f213cc056816903fe4a6c018402781aa049c042803520d20a5c07488c4804b00ac00780d500b2006406580ad006600d403d805300aa010c013804505c60092022c5ef12b228f44d48a58804f035402c80d5006a41a414b807b00aa014c065873d239a4a9c18b855b0276009c0c1820303b5010e01980d5006a01ec029802b001e0164814835a806700ac043403181aa04ca015c0d5001e37e475780490062082c79c91cd026200aa018c0d500923dd47578a5702921dac015cf4f02e5001e00780d500b200ac003800f1eea032c757801901aa01240078df91c5e0df41bd8f4f25020014253817306e204c421480430c5600c464788ca800f00ac056800f01aa016400c8007019600cc75684f509f213cc10d85ab02a2371c664828300e900ce00c800f01aa016401580070196)) (q (ReplayFast.packedGroup 5 0x40308088800302bc03480090006000400283db008a011c017806c800b00b4031807100fa00ec00b400180e205f40048003000200ec02f8005004e001c038801300be01ac01d80730be217d4005803700620114792805680172b5c01c8aa2800b01c426b805f0076001401f836a80030034009800102de1d9401380210056012417882f7007a0204014858b00f50026001802300d2002c013802507aa00240158087009200dc6d38ca9010a1d94032400980e20164026400782de007c033400580e20142001c01300060014190801105ee2ddc59f8019212a308c0078026800b02bc001807700860122001c071002602bc0348015000a0034037806b006600ec00380090242017401c804100b6000c0138073009e17d401e8afe801b01c400a806900360074013800d0056004c02482f1010100ae009806104e900760098e0d08764a047488f4f1eea017401c896f15fe00ac040400580e2004c057801500d200040b78765004e01d41578055006a050403c80051ad639fc00e81fb0c3a0202002c01300c2012404082f705f600a4438800480f3004c10d81db043218d46b4407580660d6a039cd691ae608bc64a40718c5e004e056801280db010470f81388027004c03480611a61019e10d8457004d00160458004808f0354023406581520012031c1010009001e003807302c9018611f800480bf001c0dc401d80e6007202cc007036d00f601e800480af094c002405381aa4962025d1bb000900ce0038032808747640024037813e0012016c0d5017d00a60038b86802b001c33b4013802601e40028007002a00a44ba86bb000e0c8c02940298642001435d8086802b0224014808f00da0014242935d075a090c03a807b10d200b404090b9002a0242016c9a909d61a242fc80b48053001c002832100bd004e0578049015e26d406a800520f2004c8bc8b0f156200a402c919f00c62e7a014c005090a0cbc000811f012e2f9c29f921716c2233c00a8649147a171c81d4003800e000a009cbf1011e2fba008d117000b02bc06a8919015a001c06a80050105003e2e38104800b03540078005015a025446d4009800e12cc0478010800b001c0398013006e012c047802d005200141c18f4f088e1984182830d0002037479c804304c5001600280090002001c00280130096023c0304009809601a40f74005809600dc0468073006e3ce4014801300ae002400280b906d20304032866105320f240054057800e035401b80290026012c047802d1f3601a40c24029800e004c02580370cbe3b54002805706e200a475e4057800e012c0098ed5011e015c030c02d01b9012e009808f00e6) (q (ReplayFast.packedGroup 1 0x1c07c80271ae617c42fa89e70072269a003c071000a00ec02f800300ce05bc0388005000600ec02092b92592014c0254005800202b401580888007) (ReplayFast.packedGroup 0 0x69015a01c40098001000a01ac02f803b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29883 : (runProg 6 (evenMask 217) (s29883,get4 s29883 0) p29883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h62 h64 h76 h80 h88 h92 h100 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s29883 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4391 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z5311,Z986,Z986⟩,⟨(R (R Z2078 u100 100) u103 103),Z5740,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3024⟩,⟨⟨(R u1 Z200 1),(R (R Z4636 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1196 u88 88),Z5425,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2394 45),(R (R Z6821 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨Z392,Z4834,Z392,Z392⟩,⟨(R u29 Z1474 29),Z5525,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2615 113),Z7498,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3618⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5228,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1815 u100 100),(R (R Z5625 u39 39) u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2828,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4446,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5346,Z1031,Z1031⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5782 u100 100),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3045⟩,⟨⟨(R u14 Z262 14),Z4769,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1317,Z5445,Z1317,Z1317⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3385⟩,⟨⟨(R u14 Z477 14),Z4858,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1556 29),Z5553,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2676,(R (R Z7612 u44 44) u108 108),Z2676,Z2676⟩,Z3710⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5246,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,(R u128 Z2868 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4498,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5372,Z1091,Z1091⟩,⟨Z2209,(R (R Z5820 u39 39) u103 103),Z2209,Z2209⟩,(R u128 Z3089 128)⟩,⟨⟨(R Z299 u78 78),(R Z4789 u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1358,(R (R Z5473 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462⟩,⟨⟨Z531,Z4885,Z531,Z531⟩,⟨(R u93 Z1595 93),Z5576,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u62 Z2736 62),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3765⟩,⟨⟨Z921,Z5267,Z921,Z921⟩,⟨Z1951,(R (R Z5686 u39 39) u103 103),Z1951,Z1951⟩,(R u113 Z2934 113),Z4242⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4573 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z5402,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z5856,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z351 u103 103),Z4810,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1409 u92 92),Z5494,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2556 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩,⟨⟨Z555,Z5207,Z555,Z555⟩,⟨Z1735,(R (R Z5600 u39 39) u103 103),Z1735,Z1735⟩,⟨(R Z2782 u126 126),(R (R Z7776 u44 44) u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3830⟩,⟨⟨Z953,(R (R Z5287 u39 39) u103 103),Z953,Z953⟩,⟨Z1976,Z5720,Z1976,Z1976⟩,Z2988,Z4333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5322,Z992,Z992⟩,⟨Z2083,(R (R (R Z5753 u39 39) u100 100) u103 103),Z2083,Z2083⟩,Z3030⟩,⟨⟨(R u65 Z226 65),Z4654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,Z5430,Z1200,Z1200⟩,⟨(R u109 Z2411 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3323⟩,⟨⟨(R u1 Z408 1),(R Z4839 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5529,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2645,(R (R Z7507 u24 24) u88 88),Z2645,Z2645⟩,Z3633⟩,⟨⟨(R u80 Z755 80),Z5232,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1822,(R (R Z5629 u39 39) u103 103),Z1822,Z1822⟩,(R Z2837 u103 103),(R (R Z3942 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),Z5351,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2171,(R (R Z5792 u39 39) u103 103),Z2171,Z2171⟩,Z3049⟩,⟨⟨(R u14 Z267 14),Z4773,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨(R u113 Z2507 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3412⟩,⟨⟨(R u76 Z489 76),(R Z4865 u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1566 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2680 u100 100),Z7620,(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1917 109),Z5662,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u128 Z2874 128),Z4038⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4521 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,(R Z5381 u100 100),Z1105,Z1105⟩,⟨Z2231,(R (R Z5825 u39 39) u103 103),Z2231,Z2231⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z308,Z4795,Z308,Z308⟩,⟨(R u28 Z1363 28),Z5478,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u49 Z2526 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨(R u76 Z539 76),Z4902,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5581,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u62 Z2749 62),(R (R Z7675 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3773⟩,⟨⟨Z925,(R Z5272 u100 100),Z925,Z925⟩,⟨Z1962,Z5695,Z1962,Z1962⟩,(R u62 Z2947 62),Z4261⟩⟩,⟨⟨⟨Z160,Z4602,Z160,Z160⟩,⟨Z1164,Z5408,Z1164,Z1164⟩,⟨(R u109 Z2318 109),Z5867,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3298 128)⟩,⟨⟨Z357,Z4815,Z357,Z357⟩,⟨(R u28 Z1414 28),Z5502,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2579 49),(R (R Z7335 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3560⟩,⟨⟨Z564,Z5211,Z564,Z564⟩,⟨Z1757,Z5604,Z1757,Z1757⟩,⟨Z2787,(R (R Z7780 u44 44) u108 108),Z2787,Z2787⟩,Z3860⟩,⟨⟨Z962,Z5294,Z962,Z962⟩,⟨Z2043,(R (R Z5726 u39 39) u103 103),Z2043,Z2043⟩,(R Z2995 u126 126),Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z5328,Z999,Z999⟩,⟨(R u109 Z2115 109),(R (R (R Z5762 u39 39) u100 100) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3034⟩,⟨⟨(R u65 Z239 65),Z4682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2433 u103 103),(R (R Z6863 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3331⟩,⟨⟨(R u65 Z446 65),Z4845,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5535,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2651,Z7554,Z2651,Z2651⟩,Z3656⟩,⟨⟨(R Z776 u77 77),(R Z5237 u100 100),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1830,Z5640,Z1830,Z1830⟩,Z2841,Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2184 u108 108),Z5802,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3054⟩,⟨⟨Z283,Z4777,Z283,Z283⟩,⟨Z1350,(R (R Z5456 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u113 Z2511 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨(R u76 Z501 76),Z4873,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1580 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5257,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1934,(R (R Z5672 u39 39) u103 103),Z1934,Z1934⟩,(R Z2889 u88 88),Z4202⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z5391 u39 39) u103 103),Z1127,Z1127⟩,⟨(R Z2236 u108 108),(R (R Z5831 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z332,Z4800,Z332,Z332⟩,⟨Z1374,(R (R Z5483 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u49 Z2532 49),(R (R Z7220 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨(R u76 Z544 76),Z5196,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5588 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2763,(R (R Z7682 u24 24) u88 88),Z2763,Z2763⟩,Z3817⟩,⟨⟨Z929,(R (R Z5277 u39 39) u103 103),Z929,Z929⟩,⟨Z1967,Z5702,Z1967,Z1967⟩,Z2962,Z4288⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4623 u39 39) u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1171 u24 24),Z5414,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2356 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3309 128)⟩,⟨⟨(R Z375 u16 16),Z4820,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1420 28),(R (R Z5513 u39 39) u103 103),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u49 Z2591 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5216,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1762 u100 100),(R Z5613 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2802,(R (R Z7800 u44 44) u108 108),Z2802,Z2802⟩,Z3873⟩,⟨⟨Z970,Z5299,Z970,Z970⟩,⟨Z2047,(R (R Z5731 u39 39) u103 103),Z2047,Z2047⟩,Z3005,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4439 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1009 28),Z5339,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z2128 109),(R (R (R Z5767 u39 39) u100 100) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3041⟩,⟨⟨(R u14 Z255 14),Z4708,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1299 93),Z5439,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6925 u44 44) u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3339⟩,⟨⟨Z459,(R (R Z4851 u39 39) u103 103),Z459,Z459⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R (R Z5543 u39 39) u100 100) u103 103),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2667,(R (R Z7576 u24 24) u88 88),Z2667,Z2667⟩,Z3670⟩,⟨⟨(R u80 Z811 80),Z5241,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1839 u44 44),Z5647,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R Z2864 u24 24) u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4490,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z5362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2188 u108 108),Z5808,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z292,Z4784,Z292,Z292⟩,⟨(R Z1354 u92 92),Z5461,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩,⟨⟨Z524,(R (R Z4878 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1591 93),Z5571,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2719 113),(R (R Z7664 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩,⟨⟨Z894,Z5262,Z894,Z894⟩,⟨Z1943,(R (R Z5681 u39 39) u103 103),Z1943,Z1943⟩,(R u113 Z2921 113),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R (R Z5396 u39 39) u103 103),Z1140,Z1140⟩,⟨(R Z2240 u108 108),Z5842,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u128 Z3242 128)⟩,⟨⟨Z347,Z4804,Z347,Z347⟩,⟨Z1404,Z5489,Z1404,Z1404⟩,⟨(R u113 Z2552 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩,⟨⟨(R u76 Z548 76),(R (R Z5200 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2773,(R (R Z7749 u44 44) u108 108),Z2773,Z2773⟩,Z3824⟩,⟨⟨Z933,Z5282,Z933,Z933⟩,⟨Z1972,(R Z5716 u100 100),Z1972,Z1972⟩,Z2976,Z4314⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4631 u39 39) u103 103),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1187,Z5420,Z1187,Z1187⟩,⟨Z2382,(R (R Z6799 u44 44) u108 108),Z2382,Z2382⟩,(R u128 (R Z3313 u126 126) 128)⟩,⟨⟨(R u80 Z381 80),Z4826,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u28 Z1428 28),Z5520,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u113 Z2605 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z5221,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1811,Z5619,Z1811,Z1811⟩,⟨Z2817,(R (R Z7820 u44 44) u108 108),Z2817,Z2817⟩,Z3877⟩,⟨⟨Z981,Z5304,Z981,Z981⟩,⟨Z2070,Z5735,Z2070,Z2070⟩,Z3012,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4397,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,Z5315,Z988,Z988⟩,⟨(R Z2080 u103 103),Z5742,(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3026⟩,⟨⟨(R u1 Z206 1),(R (R Z4639 u39 39) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1197 u88 88),Z5426,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R u80 Z394 80),Z4835,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5526,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u113 Z2616 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5229,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z5626 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2831,Z3882⟩⟩,⟨⟨⟨Z35,Z4449,Z35,Z35⟩,⟨(R (R Z1036 u88 88) u92 92),Z5347,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5789 u39 39) u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3046⟩,⟨⟨Z263,Z4770,Z263,Z263⟩,⟨(R u28 Z1321 28),(R (R Z5446 u39 39) u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u49 Z2496 49),(R (R Z6980 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3393⟩,⟨⟨(R u14 Z478 14),(R Z4859 u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1557 29),Z5554,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2677 u100 100),(R (R Z7613 u44 44) u108 108),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3715⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5247,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1894 u39 39),Z5658,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2869,Z4027⟩⟩,⟨⟨⟨Z87,Z4502,Z87,Z87⟩,⟨Z1095,(R Z5373 u100 100),Z1095,Z1095⟩,⟨(R Z2212 u44 44),(R (R Z5822 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z300,Z4790,Z300,Z300⟩,⟨(R Z1359 u92 92),Z5475,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2521 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩,⟨⟨(R Z535 u12 12),Z4886,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1606,Z5577,Z1606,Z1606⟩,⟨(R u62 Z2743 62),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3767⟩,⟨⟨Z922,(R Z5268 u100 100),Z922,Z922⟩,⟨Z1954,Z5688,Z1954,Z1954⟩,(R u113 Z2939 113),Z4250⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4592 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z5403,Z1146,Z1146⟩,⟨(R u109 Z2313 109),Z5857,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3295 128)⟩,⟨⟨(R Z352 u103 103),Z4812,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1410 u92 92),Z5496,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2557 113),Z7318,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3538⟩,⟨⟨Z556,Z5208,Z556,Z556⟩,⟨Z1737,Z5601,Z1737,Z1737⟩,⟨(R Z2784 u126 126),(R (R Z7777 u44 44) u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3832⟩,⟨⟨Z954,(R (R Z5288 u39 39) u103 103),Z954,Z954⟩,⟨Z2030,Z5722,Z2030,Z2030⟩,Z2992,(R (R Z4338 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,Z5324,Z993,Z993⟩,⟨(R u45 Z2084 45),(R Z5756 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3031⟩,⟨⟨(R u65 Z227 65),Z4656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5431,Z1254,Z1254⟩,⟨(R u109 Z2420 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3325⟩,⟨⟨(R u1 Z414 1),Z4840,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1489 93),Z5531,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2646,(R (R Z7532 u44 44) u108 108),Z2646,Z2646⟩,Z3647⟩,⟨⟨(R u80 Z757 80),Z5234,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1824,(R (R Z5631 u39 39) u103 103),Z1824,Z1824⟩,(R Z2838 u103 103),Z3982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5352,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2179,(R (R Z5793 u39 39) u103 103),Z2179,Z2179⟩,Z3050⟩,⟨⟨Z270,(R Z4774 u100 100),Z270,Z270⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨(R u113 Z2508 113),Z7014,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨Z495,(R (R Z4868 u39 39) u103 103),Z495,Z495⟩,⟨(R u29 Z1567 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5253,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1920 u103 103),(R (R (R Z5664 u39 39) u100 100) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u128 Z2877 128),Z4190⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4522 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R (R Z5382 u39 39) u103 103),Z1114,Z1114⟩,⟨Z2232,(R (R Z5827 u39 39) u103 103),Z2232,Z2232⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z314,Z4796,Z314,Z314⟩,⟨(R u28 Z1368 28),Z5480,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u49 Z2527 49),Z7150,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨(R u76 Z541 76),Z5193,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1659,Z5583,Z1659,Z1659⟩,⟨(R u62 Z2752 62),(R (R Z7678 u24 24) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3794⟩,⟨⟨Z926,(R Z5273 u100 100),Z926,Z926⟩,⟨Z1963,Z5698,Z1963,Z1963⟩,(R u62 Z2952 62),Z4262⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4604,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1167,Z5409,Z1167,Z1167⟩,⟨(R u109 Z2319 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3299 128)⟩,⟨⟨Z360,Z4817,Z360,Z360⟩,⟨(R u28 Z1415 28),Z5503,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2586 49),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5213,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1759 u100 100),Z5605,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2789,(R (R Z7797 u44 44) u108 108),Z2789,Z2789⟩,Z3861⟩,⟨⟨Z967,Z5295,Z967,Z967⟩,⟨Z2044,(R (R Z5727 u39 39) u103 103),Z2044,Z2044⟩,(R Z2997 u126 126),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1003 28),(R (R Z5332 u39 39) u103 103),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z2116 109),(R (R (R Z5763 u39 39) u100 100) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3035⟩,⟨⟨(R Z244 u77 77),Z4694,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),Z5436,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2435,(R (R Z6866 u44 44) u108 108),Z2435,Z2435⟩,Z3333⟩,⟨⟨(R u65 Z447 65),Z4846,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2659,(R (R Z7570 u24 24) u88 88),Z2659,Z2659⟩,Z3661⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5238,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1831,Z5642,Z1831,Z1831⟩,Z2843,Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4474 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1065,Z5358,Z1065,Z1065⟩,⟨(R Z2185 u108 108),Z5803,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u28 Z3056 28)⟩,⟨⟨Z285,Z4780,Z285,Z285⟩,⟨Z1351,Z5457,Z1351,Z1351⟩,⟨(R u113 Z2512 113),Z7025,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3428⟩,⟨⟨Z505,Z4875,Z505,Z505⟩,⟨(R u93 Z1581 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5259,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1936,Z5675,Z1936,Z1936⟩,(R u49 Z2895 49),Z4206⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4529,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R (R Z5392 u39 39) u103 103),Z1128,Z1128⟩,⟨(R Z2237 u108 108),(R (R Z5832 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z334,Z4801,Z334,Z334⟩,⟨Z1376,(R (R Z5484 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨(R u76 Z545 76),Z5197,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5589,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R (R Z7734 u44 44) u108 108),Z2764,Z2764⟩,Z3820⟩,⟨⟨Z930,Z5279,Z930,Z930⟩,⟨Z1968,Z5706,Z1968,Z1968⟩,(R u62 Z2964 62),Z4296⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4625 u39 39) u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1172 u24 24),Z5416,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2357 109),Z6725,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4822,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 Z1422 28),Z5515,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2602 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5217,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1763,(R Z5614 u100 100),Z1763,Z1763⟩,⟨Z2805,(R (R Z7801 u44 44) u108 108),Z2805,Z2805⟩,Z3874⟩,⟨⟨Z971,Z5300,Z971,Z971⟩,⟨Z2048,Z5732,Z2048,Z2048⟩,Z3006,Z4357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4440 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5343,Z1018,Z1018⟩,⟨Z2133,(R Z5770 u100 100),Z2133,Z2133⟩,Z3042⟩,⟨⟨(R u14 Z256 14),Z4710,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1304,Z5440,Z1304,Z1304⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6947 u24 24) u88 88),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u14 Z465 14),Z4852,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1553,(R Z5546 u100 100),Z1553,Z1553⟩,⟨Z2669,(R (R Z7598 u44 44) u108 108),Z2669,Z2669⟩,Z3675⟩,⟨⟨(R u80 Z812 80),Z5242,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1840 u44 44),(R Z5653 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4017 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z5363 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2189,Z5813,Z2189,Z2189⟩,(R u128 Z3079 128)⟩,⟨⟨(R Z294 u78 78),Z4786,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1355 u92 92),Z5463,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3456⟩,⟨⟨Z525,(R (R Z4879 u39 39) u103 103),Z525,Z525⟩,⟨(R u93 Z1592 93),Z5572,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2720 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩,⟨⟨Z907,Z5263,Z907,Z907⟩,⟨(R Z1945 u46 46),(R (R Z5682 u39 39) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u113 Z2927 113),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z5398,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2241,Z5844,Z2241,Z2241⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z348 u103 103),(R (R Z4805 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1406,Z5490,Z1406,Z1406⟩,⟨(R u113 Z2553 113),Z7269,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3524⟩,⟨⟨Z550,Z5203,Z550,Z550⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5593,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2776,(R (R Z7751 u44 44) u108 108),Z2776,Z2776⟩,Z3825⟩,⟨⟨Z934,Z5284,Z934,Z934⟩,⟨Z1973,(R (R Z5717 u39 39) u103 103),Z1973,Z1973⟩,Z2982,Z4318⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4632 u39 39) u103 103),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1190,Z5422,Z1190,Z1190⟩,⟨(R u45 Z2383 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨(R u80 Z384 80),Z4827,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u28 Z1431 28),Z5521,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2612 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z5223,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5620,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2818,(R (R Z7821 u44 44) u108 108),Z2818,Z2818⟩,Z3878⟩,⟨⟨Z983,Z5306,Z983,Z983⟩,⟨Z2072,Z5737,Z2072,Z2072⟩,Z3016,Z4377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4401,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z5317 u100 100),Z989,Z989⟩,⟨(R (R Z2081 u100 100) u103 103),Z5744,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3028⟩,⟨⟨(R u1 Z207 1),(R (R Z4647 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1198 u88 88),Z5427,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2398 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3320⟩,⟨⟨(R u80 Z397 80),Z4837,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5230,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1819,(R (R Z5627 u39 39) u103 103),Z1819,Z1819⟩,(R Z2834 u103 103),Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5348,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5790 u39 39) u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3047⟩,⟨⟨(R u14 Z264 14),Z4771,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u28 Z1322 28),Z5447,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u49 Z2505 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3395⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4860 u39 39) u100 100) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1564 29),Z5556,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2678 u100 100),(R (R Z7615 u44 44) u108 108),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3719⟩,⟨⟨Z830,Z5249,Z830,Z830⟩,⟨(R u109 Z1905 109),Z5659,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 Z2871 128),Z4032⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R (R (R Z5374 u39 39) u100 100) u103 103),Z1101,Z1101⟩,⟨Z2229,(R (R Z5823 u39 39) u103 103),Z2229,Z2229⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z302,(R (R Z4791 u39 39) u103 103),Z302,Z302⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨Z2522,(R (R Z7115 u24 24) u88 88),Z2522,Z2522⟩,Z3464⟩,⟨⟨(R Z536 u12 12),Z4888,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5578,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u62 Z2745 62),(R (R Z7673 u24 24) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3769⟩,⟨⟨Z923,(R (R (R Z5269 u39 39) u100 100) u103 103),Z923,Z923⟩,⟨Z1956,Z5689,Z1956,Z1956⟩,(R Z2942 u125 125),Z4254⟩⟩,⟨⟨⟨Z139,Z4597,Z139,Z139⟩,⟨(R Z1147 u88 88),Z5405,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2314 109),Z5859,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3296 128)⟩,⟨⟨Z353,Z4813,Z353,Z353⟩,⟨(R Z1411 u92 92),Z5499,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2558 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3540⟩,⟨⟨Z557,Z5209,Z557,Z557⟩,⟨Z1755,Z5602,Z1755,Z1755⟩,⟨(R Z2785 u126 126),(R (R Z7778 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3854⟩,⟨⟨Z959,(R (R Z5289 u39 39) u103 103),Z959,Z959⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,(R Z2993 u126 126),(R (R Z4340 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z997 28),Z5326,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u45 Z2096 45),(R Z5757 u100 100),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3032⟩,⟨⟨(R u65 Z232 65),Z4662,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,Z5432,Z1278,Z1278⟩,⟨(R u109 Z2421 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3326⟩,⟨⟨(R u65 Z440 65),(R (R Z4841 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z5533,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2647,(R (R Z7549 u44 44) u108 108),Z2647,Z2647⟩,Z3651⟩,⟨⟨(R u80 Z758 80),Z5235,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,(R Z2839 u103 103),Z3986⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5353 u100 100),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2182,(R (R Z5795 u39 39) u103 103),Z2182,Z2182⟩,Z3051⟩,⟨⟨Z276,Z4775,Z276,Z276⟩,⟨Z1342,Z5453,Z1342,Z1342⟩,⟨(R u113 Z2509 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨(R u76 Z499 76),Z4869,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1568 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2687 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1924,(R Z5667 u100 100),Z1924,Z1924⟩,(R u128 Z2880 128),Z4194⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4523 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5387,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2233,(R (R Z5828 u39 39) u103 103),Z2233,Z2233⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨(R Z323 u39 39),Z4798,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1369 28),(R (R Z5481 u39 39) u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2528 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨(R u76 Z542 76),Z5194,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5585,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2754 62),(R (R Z7679 u24 24) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3810⟩,⟨⟨Z927,(R Z5274 u100 100),Z927,Z927⟩,⟨Z1965,Z5699,Z1965,Z1965⟩,(R u62 Z2958 62),Z4263⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4605,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1169 u24 24),Z5411,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2322 109),Z6721,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3307 128)⟩,⟨⟨Z366,(R (R Z4818 u39 39) u103 103),Z366,Z366⟩,⟨(R u28 Z1417 28),Z5507,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u49 Z2588 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3582⟩,⟨⟨(R u76 Z593 76),(R (R Z5214 u39 39) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1760 u100 100),Z5607,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2792,(R (R Z7798 u44 44) u108 108),Z2792,Z2792⟩,Z3866⟩,⟨⟨Z968,Z5297,Z968,Z968⟩,⟨Z2045,(R (R Z5728 u39 39) u103 103),Z2045,Z2045⟩,(R Z2998 u126 126),Z4349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1004 28),Z5335,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z2121 109),(R (R (R Z5764 u39 39) u100 100) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3037⟩,⟨⟨Z247,Z4696,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5437,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6867 u44 44) u108 108),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3335⟩,⟨⟨(R u65 Z452 65),Z4848,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2661,(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),Z2661,Z2661⟩,Z3665⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5239 u39 39) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1834,Z5644,Z1834,Z1834⟩,Z2846,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4483 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z5359,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2186 u108 108),Z5804,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u28 Z3061 28)⟩,⟨⟨Z286,Z4781,Z286,Z286⟩,⟨Z1352,Z5458,Z1352,Z1352⟩,⟨(R u113 Z2513 113),(R (R Z7046 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3451⟩,⟨⟨(R Z510 u78 78),(R (R Z4876 u39 39) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1583 93),Z5567,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2713 113),(R (R Z7662 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5260 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,Z5677,Z1937,Z1937⟩,(R u49 Z2908 49),Z4210⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4534,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z5393 u39 39) u103 103),Z1138,Z1138⟩,⟨(R Z2238 u108 108),(R (R Z5834 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z340,Z4802,Z340,Z340⟩,⟨Z1401,(R (R Z5485 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u113 Z2550 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩,⟨⟨(R u76 Z546 76),(R Z5198 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5590 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2770,(R (R Z7741 u44 44) u108 108),Z2770,Z2770⟩,Z3821⟩,⟨⟨Z931,Z5280,Z931,Z931⟩,⟨Z1969,(R (R (R Z5709 u39 39) u100 100) u103 103),Z1969,Z1969⟩,(R u62 Z2965 62),Z4298⟩⟩,⟨⟨⟨Z179,(R (R Z4627 u39 39) u103 103),Z179,Z179⟩,⟨(R Z1173 u24 24),Z5418,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2360 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4823,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1424 28),Z5516,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2603 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3595⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5218,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1765,(R Z5616 u100 100),Z1765,Z1765⟩,⟨(R Z2810 u39 39),(R (R Z7818 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3875⟩,⟨⟨Z979,Z5302,Z979,Z979⟩,⟨Z2049,Z5733,Z2049,Z2049⟩,Z3009,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4442,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R (R Z5344 u39 39) u103 103),Z1019,Z1019⟩,⟨Z2136,(R Z5773 u100 100),Z2136,Z2136⟩,Z3043⟩,⟨⟨(R u14 Z258 14),Z4718,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1307,Z5442,Z1307,Z1307⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6959 u24 24) u88 88),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3352⟩,⟨⟨(R u14 Z466 14),Z4855,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1554 29),(R Z5547 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2672,(R (R Z7605 u44 44) u108 108),Z2672,Z2672⟩,Z3677⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5243,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1843 u44 44),Z5654,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4494,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2203,(R (R Z5818 u39 39) u103 103),Z2203,Z2203⟩,Z3080⟩,⟨⟨(R Z295 u78 78),Z4787,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5464 u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩,⟨⟨Z529,(R (R Z4880 u39 39) u103 103),Z529,Z529⟩,⟨(R u93 Z1593 93),Z5573,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3763⟩,⟨⟨Z908,Z5264,Z908,Z908⟩,⟨(R Z1946 u46 46),(R (R Z5683 u39 39) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u113 Z2928 113),Z4236⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4559 u39 39) u100 100) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z5399,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2302 45),Z5853,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z349 u103 103),Z4806,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1407 u92 92),Z5491,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2554 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3525⟩,⟨⟨Z551,Z5204,Z551,Z551⟩,⟨Z1712,(R Z5598 u100 100),Z1712,Z1712⟩,⟨Z2779,(R (R Z7752 u44 44) u108 108),Z2779,Z2779⟩,Z3827⟩,⟨⟨Z936,(R (R Z5285 u39 39) u103 103),Z936,Z936⟩,⟨Z1974,Z5718,Z1974,Z1974⟩,Z2986,Z4322⟩⟩,⟨⟨⟨Z194,(R (R Z4633 u39 39) u103 103),Z194,Z194⟩,⟨Z1193,(R (R Z5423 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u45 Z2385 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z386,(R (R Z4830 u39 39) u103 103),Z386,Z386⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z5522 u100 100),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u113 Z2613 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3615⟩,⟨⟨Z724,Z5226,Z724,Z724⟩,⟨(R (R Z1813 u100 100) u103 103),Z5621,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2820,(R (R Z7824 u44 44) u108 108),Z2820,Z2820⟩,Z3879⟩,⟨⟨Z984,Z5307,Z984,Z984⟩,⟨Z2076,Z5738,Z2076,Z2076⟩,Z3018,Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z991 28),Z5318,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z2082 u100 100),Z5749,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3029⟩,⟨⟨(R u65 Z221 65),Z4650,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5428,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2409 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3321⟩,⟨⟨(R Z402 u88 88),Z4838,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1485 93),Z5528,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2628,(R (R Z7506 u24 24) u88 88),Z2628,Z2628⟩,Z3632⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5231,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1821,(R (R Z5628 u39 39) u103 103),Z1821,Z1821⟩,(R Z2836 u103 103),Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),Z5349,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2170,(R (R Z5791 u39 39) u103 103),Z2170,Z2170⟩,Z3048⟩,⟨⟨(R u14 Z265 14),Z4772,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u28 Z1323 28),Z5448,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2506 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩,⟨⟨(R u76 Z488 76),(R Z4864 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1565 29),Z5558,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2679 u100 100),(R (R Z7616 u44 44) u108 108),(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5250 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),Z5660,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2872,Z4034⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4514 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,(R Z5379 u100 100),Z1102,Z1102⟩,⟨Z2230,(R (R Z5824 u39 39) u103 103),Z2230,Z2230⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z305,Z4792,Z305,Z305⟩,⟨(R u28 Z1362 28),Z5477,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u49 Z2525 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨(R Z537 u12 12),Z4900,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5580,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u62 Z2748 62),(R (R Z7674 u24 24) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3771⟩,⟨⟨Z924,(R Z5270 u100 100),Z924,Z924⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,Z2946,Z4258⟩⟩,⟨⟨⟨Z141,Z4599,Z141,Z141⟩,⟨Z1148,Z5407,Z1148,Z1148⟩,⟨(R u109 Z2315 109),Z5865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3297 128)⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨Z1412,Z5500,Z1412,Z1412⟩,⟨Z2574,(R (R Z7325 u44 44) u108 108),Z2574,Z2574⟩,Z3559⟩,⟨⟨Z558,Z5210,Z558,Z558⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨(R Z2786 u126 126),(R (R Z7779 u44 44) u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3857⟩,⟨⟨Z960,(R (R Z5291 u39 39) u103 103),Z960,Z960⟩,⟨Z2042,(R (R Z5725 u39 39) u103 103),Z2042,Z2042⟩,(R Z2994 u126 126),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4425,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z998 28),Z5327,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u109 Z2110 109),(R (R (R Z5761 u39 39) u100 100) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3033⟩,⟨⟨(R u65 Z233 65),Z4676,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2424 109),Z6861,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3327⟩,⟨⟨(R u65 Z441 65),Z4842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2648,(R (R Z7550 u44 44) u108 108),Z2648,Z2648⟩,Z3654⟩,⟨⟨(R u80 Z759 80),Z5236,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,Z2840,Z3989⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5354,Z1042,Z1042⟩,⟨(R Z2183 u108 108),Z5797,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3052⟩,⟨⟨Z277,(R (R Z4776 u39 39) u103 103),Z277,Z277⟩,⟨Z1343,Z5455,Z1343,Z1343⟩,⟨(R u113 Z2510 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3424⟩,⟨⟨(R u76 Z500 76),Z4872,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1569 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5255,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1931,(R Z5669 u100 100),Z1931,Z1931⟩,(R u128 Z2883 128),Z4201⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4524 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5390 u39 39) u103 103),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2235,(R (R Z5829 u39 39) u103 103),Z2235,Z2235⟩,Z3211⟩,⟨⟨Z329,Z4799,Z329,Z329⟩,⟨(R u28 Z1370 28),(R (R Z5482 u39 39) u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2531 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩,⟨⟨(R u76 Z543 76),Z5195,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2757,(R (R Z7680 u24 24) u88 88),Z2757,Z2757⟩,Z3813⟩,⟨⟨Z928,(R Z5276 u100 100),Z928,Z928⟩,⟨Z1966,Z5701,Z1966,Z1966⟩,(R u62 Z2959 62),(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨⟨Z173,(R (R Z4621 u39 39) u103 103),Z173,Z173⟩,⟨(R Z1170 u24 24),Z5412,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6722,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u128 Z3308 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4819,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1418 28),Z5509,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2590 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3585⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5215,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1761 u100 100),(R (R (R Z5609 u39 39) u100 100) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2796,(R (R Z7799 u44 44) u108 108),Z2796,Z2796⟩,Z3868⟩,⟨⟨Z969,Z5298,Z969,Z969⟩,⟨Z2046,(R (R Z5729 u39 39) u103 103),Z2046,Z2046⟩,Z2999,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4438 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z5337,Z1005,Z1005⟩,⟨(R u109 Z2122 109),(R (R (R Z5765 u39 39) u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3038⟩,⟨⟨(R u14 Z249 14),Z4700,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1293 93),Z5438,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6889 u24 24) u88 88),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3337⟩,⟨⟨(R Z455 u77 77),Z4850,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1531 93),Z5541,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2663,(R (R Z7572 u24 24) u88 88),Z2663,Z2663⟩,Z3668⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5240,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1837,Z5646,Z1837,Z1837⟩,Z2852,(R Z4009 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4486,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z5360,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2187,Z5806,Z2187,Z2187⟩,(R u28 Z3067 28)⟩,⟨⟨Z289,Z4783,Z289,Z289⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u113 Z2514 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3452⟩,⟨⟨Z512,(R (R Z4877 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1590 93),Z5569,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2714 113),(R (R Z7663 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨Z883,Z5261,Z883,Z883⟩,⟨Z1940,(R (R Z5680 u39 39) u103 103),Z1940,Z1940⟩,(R u49 Z2913 49),(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z5394 u39 39) u103 103),Z1139,Z1139⟩,⟨(R Z2239 u108 108),(R (R Z5836 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z343,(R Z4803 u100 100),Z343,Z343⟩,⟨Z1402,(R (R Z5487 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u113 Z2551 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩,⟨⟨(R u76 Z547 76),Z5199,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5591,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2772,(R (R Z7748 u44 44) u108 108),Z2772,Z2772⟩,Z3823⟩,⟨⟨Z932,Z5281,Z932,Z932⟩,⟨Z1971,(R Z5714 u100 100),Z1971,Z1971⟩,Z2975,Z4313⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4629 u39 39) u103 103),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1186,Z5419,Z1186,Z1186⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6794 u24 24) u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(R u128 (R Z3312 u126 126) 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4825,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 Z1426 28),Z5518,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u113 Z2604 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3596⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z5219,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1791 u39 39),(R (R Z5617 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2815,(R (R Z7819 u44 44) u108 108),Z2815,Z2815⟩,Z3876⟩,⟨⟨Z980,Z5303,Z980,Z980⟩,⟨Z2050,Z5734,Z2050,Z2050⟩,Z3011,Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5345,Z1025,Z1025⟩,⟨Z2156,(R Z5774 u100 100),Z2156,Z2156⟩,Z3044⟩,⟨⟨(R u14 Z261 14),Z4726,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u28 Z1309 28),Z5443,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6974 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3372⟩,⟨⟨(R u14 Z476 14),Z4856,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1555 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2675 u100 100),Z7606,(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3708⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5244,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1844 u44 44),(R (R Z5655 u39 39) u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2867,(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),Z5368,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2205,(R (R Z5819 u39 39) u103 103),Z2205,Z2205⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z297 u78 78),Z4788,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R Z5465 u39 39) u100 100) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2518 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩,⟨⟨Z530,(R (R Z4882 u39 39) u103 103),Z530,Z530⟩,⟨(R u93 Z1594 93),Z5574,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2734,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),Z2734,Z2734⟩,Z3764⟩,⟨⟨Z920,Z5265,Z920,Z920⟩,⟨(R Z1948 u46 46),(R (R Z5684 u39 39) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u113 Z2933 113),Z4238⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4560 u39 39) u100 100) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z5400,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2303 45),Z5854,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z350 u103 103),Z4809,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1408 u92 92),Z5493,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2555 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨Z554,Z5205,Z554,Z554⟩,⟨Z1723,Z5599,Z1723,Z1723⟩,⟨(R Z2781 u126 126),(R (R Z7769 u44 44) u108 108),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3829⟩,⟨⟨Z941,(R (R Z5286 u39 39) u103 103),Z941,Z941⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,Z2987,Z4326⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4635 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5424,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2386 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R u80 Z390 80),Z4831,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u28 (R Z1439 u12 12) 28),(R (R Z5524 u39 39) u103 103),(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u113 Z2614 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3617⟩,⟨⟨Z742,(R (R Z5227 u39 39) u103 103),Z742,Z742⟩,⟨(R (R Z1814 u100 100) u103 103),Z5622,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2822,(R (R Z7830 u44 44) u108 108),Z2822,Z2822⟩,Z3880⟩,⟨⟨Z985,Z5309,Z985,Z985⟩,⟨(R (R Z2077 u100 100) u103 103),Z5739,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3022,(R Z4381 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29883 ok29883)
