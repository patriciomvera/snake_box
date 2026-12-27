import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 8707800026287440527368) (lf 57349)) (node (lf 8486285992611741450374) (lf 6641584557038233780252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325832) (lf 9150548925446248644652) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315742763) (lf 1130534357481406472) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342520455) (lf 878296495940796446) (lf 891790796243107854) (lf 11342520455)) (node (lf 7449468971) (lf 6420223629252828135454) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 109963242962996) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205973) (lf 85222083821588) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1543675923) (lf 95668450885678) (lf 1153052356557783062) (lf 1543675923)) (node (lf 65424633159703) (lf 9371900839435329765406) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1135019264605519936) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 1130537658029604902) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 963882483530252364) (lf 1099008059235991608) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 116559507521576) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1135023662652096590) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 1071984265065775208) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3277175) (lf 738667308461096972) (lf 1335435)) (node (lf 7046766629) (lf 7822203199355556839452) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 9150404811357684154414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 137998104985612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 963857187447791646) (lf 140747018780686) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9371720695450234617886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 123157382692916) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 747682760361295894) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136283283) (lf 12080144436) (lf 8560181053094384680996) (lf 117110136283283)) (node (lf 66524816023593) (lf 7527046293573482151976) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832804045) (lf 15033172032) (lf 14832804045) (lf 14832804045)) (node (lf 141304157634784) (lf 10402840632) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14966579343) (lf 138546787237955) (lf 1099005860212703300) (lf 14966579343)) (node (lf 1728707) (lf 9150368781461153497132) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 123159530176596) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 138005084815476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 1153035863212032012) (lf 9463472261)) (node (lf 127554691580040) (lf 954848888547180572) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806795) (lf 7822338317239982850094) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485231) (lf 140747891376140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918820095354028164) (lf 878301994170105896) (lf 8707908119275567382548) (lf 918820095354028164)) (node (lf 16308953267) (lf 810734799580200990) (lf 16308953267) (lf 16308953267)) (node (lf 8120885333) (lf 918834384776822838) (lf 8120885333) (lf 8120885333)) (node (lf 66528306077753) (lf 140754333909014) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10256777044238822162438) (lf 1144014371850010678) (lf 1044926379994841126) (lf 10256777044238822162438)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 7896161336625625464904) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 138005084799044) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 14362894422) (lf 1062958371630317638) (lf 29140078370853)) (node (lf 118210990497927) (lf 918828887084367916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 139653010145376) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 7305577260705321746440) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764917767) (lf 918820090991370268) (lf 738668408778031118) (lf 4764917767)) (node (lf 7315234853) (lf 116558702215196) (lf 7315234853) (lf 7315234853)) (node (lf 6510223439) (lf 136351119769646) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415221) (lf 1130531059349127182) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 95667109314694) (lf 819749701120606252) (lf 936831191234314262) (lf 95667109314694)) (node (lf 134702322573461) (lf 918821190637289502) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007711) (lf 9150593966940080570422) (lf 1007711) (lf 1007711)) (node (lf 14020088513050675347516) (lf 137999716106276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782145159) (lf 139648916504640) (lf 1062940779444273190) (lf 118209782145159)) (node (lf 8389107757) (lf 900812289685913640) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 1135019264605536332) (lf 15101305041) (lf 15101305041)) (node (lf 3359007) (lf 140754334302278) (lf 3359007) (lf 3359007))) (node (node (lf 8412490009117514285188) (lf 16644595832) (lf 1071986461606002796) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 112161729380396) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 1130493675550572552) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3318163) (lf 747672312853348360) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3309933) (lf 1044909888260341768) (lf 286739)) (node (lf 2751782949) (lf 92369446043676) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 139649520484396) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 137997837058056) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111941) (lf 89620801388574) (lf 7674737325460087685134) (lf 110512261111941)) (node (lf 61026049810471) (lf 92369580261406) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933397) (lf 112162266251316) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461493) (lf 936833944576983060) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 95662746656814) (lf 7674593222366639472676) (lf 12013723795)) (node (lf 104465887019158) (lf 123155906297886) (lf 104465887019158) (lf 104465887019158)) (node (lf 6510321741) (lf 639040) (lf 6510321741) (lf 6510321741)) (node (lf 1153061709118423230) (lf 10402431032) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10537312397) (lf 13691805772) (lf 936857579513495620) (lf 10537312397)) (node (lf 12819292319) (lf 9150548923247225389096) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 15033172046) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 140754334580840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 76970377805836) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 8264952078723155656732) (lf 3825541129) (lf 3825541129)) (node (lf 130306155323595) (lf 95662746632238) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598572) (lf 1130512367516958732) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020136461) (lf 10603749406) (lf 738671706507608084) (lf 3020136461)) (node (lf 385065) (lf 7379481342685233922078) (lf 385065) (lf 385065)) (node (lf 7986667543) (lf 139650057355316) (lf 7986667543) (lf 7986667543)) (node (lf 69826975031351) (lf 85222218039318) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 900827140072210486) (lf 8560226089090658467876) (lf 12147925125)) (node (lf 1007677) (lf 9150359772062875484200) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 16912449600) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 108859906113604) (lf 3219847) (lf 3219847))) (node (node (lf 1843359) (lf 963886874261880899) (lf 129750291808324) (lf 1843359)) (node (lf 46734412128261) (lf 7527082324569524437036) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 139652204838996) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 630578719186059272) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 878288799225069596) (lf 6051198666989325418510) (lf 11074117765)) (node (lf 11745468587) (lf 1144000075715313692) (lf 11745468587) (lf 11745468587)) (node (lf 61028197556295) (lf 1008901980485697582) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877742) (lf 738675560569667598) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707908) (lf 954870334661230632) (lf 6125057705276382412822) (lf 918828892453707908)) (node (lf 64325255864371) (lf 100066161770526) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510256201) (lf 9371864823832450269238) (lf 6510256201) (lf 6510256201)) (node (lf 140754200461544) (lf 90170355908644) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14429642899) (lf 5235040320) (lf 936839987327434790) (lf 14429642899)) (node (lf 2056363) (lf 7527091329569755938856) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 9371900862525073948744) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 17181925444) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414891845003001860) (lf 1144031966183538774) (lf 9003056057440805912656) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 1008900880973955116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 139654889193596) (lf 16040927463) (lf 16040927463)) (node (lf 3408207) (lf 675614715459846152) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 954852741669879836) (lf 8781388847497343172622) (lf 11208302727)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 7896026217641687826484) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300565) (lf 1130537656418992142) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1006739465) (lf 918841537910636588) (lf 936831191234412566) (lf 1006739465)) (node (lf 134702322458773) (lf 9150503881753393463326) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 109956397858880) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 91269867536422) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237129) (lf 963880282359513160) (lf 129749620391992) (lf 1237129)) (node (lf 16980091061) (lf 109962437656616) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 9298113888429124780108) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1130533262801600592) (lf 3490079) (lf 3490079))) (node (node (lf 88858040197222780681601030) (lf 17046986878) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 954857684640317484) (lf 4899512329) (lf 4899512329)) (node (lf 128108608430249) (lf 137997836550152) (lf 128108608430249) (lf 128108608430249)) (node (lf 3514795) (lf 936823494652919816) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 140746616127496) (lf 1204357)) (node (lf 3825541159) (lf 6715389547731715719196) (lf 3825541159) (lf 3825541159)) (node (lf 1053954476615417994) (lf 7822230230848925761582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 698139315498287116) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 918823944785068062) (lf 8560226076996030562318) (lf 1006739467)) (node (lf 131404458746023) (lf 6641602572536254922782) (lf 131404458746023) (lf 131404458746023)) (node (lf 7852433429) (lf 1116991671688085556) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618382004) (lf 1062934734143586324) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1220629) (lf 11677491246) (lf 936838887815708708) (lf 1220629)) (node (lf 35737953558581) (lf 139648580960286) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 963886874261880896) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002337) (lf 114359611818040) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302559) (lf 117660831105102) (lf 108859570569284) (lf 1302559)) (node (lf 17114325151) (lf 136350717116456) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 17046683726) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 1130537662727225452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 891789696731480076) (lf 2483101701)) (node (lf 92919941079177) (lf 8264961085922410414108) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 1116988373153087534) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 1130531059214909452) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95118293049483) (lf 1134993975838007326) (lf 8560036929110215540756) (lf 95118293049483)) (node (lf 532525) (lf 8264925058224903012382) (lf 532525) (lf 532525)) (node (lf 122060220809414) (lf 1008906378532094006) (lf 122060220809414) (lf 122060220809414)) (node (lf 113039213253971785714155574) (lf 936833944711200790) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 117108525670533) (lf 963870381587324982) (lf 1044925281423130660) (lf 117108525670533)) (node (lf 1548467) (lf 783718698434543656) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1144052852273938496) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 114357464334404) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 14227767363) (lf 8707800060372300988486) (lf 319523)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 123159664394326) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 5534662808028219293704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 774704902311346204) (lf 6124994650483552600078) (lf 1006706695)) (node (lf 15772016811) (lf 9371846795140289593372) (lf 15772016811) (lf 15772016811)) (node (lf 100948774286038799349235726) (lf 116559910174766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 78073580421134) (lf 1990771) (lf 1990771))) (node (node (lf 3154370575) (lf 11274616867) (lf 7674584207470803320854) (lf 3154370575)) (node (lf 64325255864341) (lf 954849988058808350) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054145634376) (lf 1135007169977630774) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140754200461544) (lf 936838890701586468) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12282159239) (lf 123158389325888) (lf 8560181054193896308774) (lf 12282159239)) (node (lf 4362575925) (lf 9150404808059149271080) (lf 4362575925) (lf 4362575925)) (node (lf 1144037465621446814) (lf 123158724870216) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277079) (lf 1130531063107223622) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 1117015865977405536) (lf 1062963869188456528) (lf 125905692598437)) (node (lf 1646665) (lf 1144008871808335916) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 698134917183275016) (lf 16040911015) (lf 16040911015)) (node (lf 3211609) (lf 6125057697579801018376) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 747675611388231694) (lf 13355835527)) (node (lf 846771849111306380) (lf 9371954881531346681884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15034097864) (lf 98961281515572) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028083) (lf 698140415546802196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435940873) (lf 954857684640038947) (lf 8560181045397803286550) (lf 5435940873)) (node (lf 1098977826827436180) (lf 1008893184392675358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 13422362688) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345131196) (lf 936839992360697894) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 237595) (lf 13422362691) (lf 1062958370958917688) (lf 237595)) (node (lf 1135011022027194524) (lf 7822338313941447966760) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 106994141370981130044981282) (lf 136353133035596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1130537660848177232) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 1144050657881211000) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028745) (lf 1135001672419491884) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 1130512367248523272) (lf 136904835670185) (lf 136904835670185)) (node (lf 3228003) (lf 936823494653018120) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3162487) (lf 7674485122781442850828) (lf 1204359)) (node (lf 57728185999399) (lf 9150359765465805717532) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 819750794927980590) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1130493675819008012) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 954852741804097566) (lf 1044913186795225102) (lf 9597722763)) (node (lf 1071961176664260774) (lf 8264916051025648255006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 116560312827956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511283) (lf 1130537656821645332) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10182981059645083369476) (lf 963877534721294388) (lf 1044925280483311652) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 6641602578033813061672) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 1135023662652096576) (lf 8389369885) (lf 8389369885)) (node (lf 141304291885304) (lf 129752774836280) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10551960982613777399822) (lf 639043) (lf 1071971067906097220) (lf 10551960982613777399822)) (node (lf 614467) (lf 783720897457799212) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 117661971955796) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 138004547944556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 8560226075896518934540) (lf 4630618117)) (node (lf 92919873962120) (lf 9371765730346996776988) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062963875027697804) (lf 7896107279136445759534) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438291535) (lf 1130534357749841932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479093893) (lf 1144021518340046878) (lf 140747421024276) (lf 112710479093893)) (node (lf 12282405043) (lf 9371729702649489375262) (lf 12282405043) (lf 12282405043)) (node (lf 122060220711062) (lf 7896107283534492270646) (lf 122060220711062) (lf 122060220711062)) (node (lf 8121147497) (lf 1130534358420930582) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237015) (lf 12214362166) (lf 140748495175716) (lf 1237015)) (node (lf 1564851) (lf 9297942731852075089960) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 954873077803106376) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 129752774836292) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1153035867104346182) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 7822239236948668891180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 139652339056726) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 7305550239107557474312) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 878301993364799516) (lf 675618017350172686) (lf 1543626759)) (node (lf 3020251149) (lf 9298077833243826683932) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 117659421818926) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 891797947900542990) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911371) (lf 1135014319756378152) (lf 747680005273993238) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 1116979577060065310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248956256328) (lf 9150539923744552026166) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2089211) (lf 1130533259848810532) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 1597504) (lf 8781587019075087368230) (lf 118208171532435)) (node (lf 4094074925) (lf 1116985074618204200) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 9372062992111659581512) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440925) (lf 1130534361642156102) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499013) (lf 1144037463741677664) (lf 140751447965776) (lf 99517413499013)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 698139315229851656) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359067) (lf 747672308692598792) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318951071772) (lf 1044913185855307790) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 9298275991627431346204) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1116991671687970868) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 747682760227078164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 663565) (lf 11544059948) (lf 8707908120375079010326) (lf 663565)) (node (lf 31339772698647) (lf 7896161313535881281566) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 112155421147200) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1062940781927301158) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1062963868517138488) (lf 1269907)) (node (lf 4362592287) (lf 9298077839840896450600) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 9372062994310682837068) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 140751448006736) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 86871887822876) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035209) (lf 9150539918246993887276) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 1130531058946473992) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211625) (lf 7674737322161552801800) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 936823497203253256) (lf 155653)) (node (lf 8486322021408760414342) (lf 756690503600504860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747592) (lf 123156845821996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960523) (lf 1098963530357309448) (lf 7449960523) (lf 7449960523))) (node (node (lf 13490004103) (lf 783713199668355102) (lf 936826793187901454) (lf 13490004103)) (node (lf 3154436111) (lf 6715371534432717832222) (lf 3154436111) (lf 3154436111)) (node (lf 16309182611) (lf 9298059832039456702516) (lf 16309182611) (lf 16309182611)) (node (lf 136905641205941) (lf 137998641954836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 95662008434734) (lf 140747555651606) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1144026463994478656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358887615) (lf 91269867946022) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164998020038606868) (lf 13690830883) (lf 129750291808312) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1144030862041055310) (lf 1892515) (lf 1892515)) (node (lf 3195179) (lf 1130534363923857512) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3309943) (lf 7305649320498383061004) (lf 1597579)) (node (lf 31338833158153) (lf 95667980976156) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 9371765740242601426990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 85221546950668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 963877533244899358) (lf 6051207677487115059220) (lf 13624500363)) (node (lf 4362461229) (lf 6641611579735509680158) (lf 4362461229) (lf 4362461229)) (node (lf 7986667603) (lf 9150593965840568942644) (lf 7986667603) (lf 7986667603)) (node (lf 69826975260727) (lf 1130494776001740822) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10537312389) (lf 13087703092) (lf 8707755005684329529380) (lf 10537312389)) (node (lf 11511308765289750364200) (lf 774711500119310376) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353237) (lf 1117015860944044096) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 16845291576) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 138551552344142) (lf 127551268520004) (lf 105014031999119)) (node (lf 46734412161093) (lf 9371729710346070769708) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9150593983432754987092) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 140754334679156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 1062926485793112076) (lf 10000343173)) (node (lf 127554691563656) (lf 10469507100) (lf 127554691563656) (lf 127554691563656)) (node (lf 61028331806791) (lf 112161863598126) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773452463) (lf 698139315632504846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828891447050372) (lf 107213658521640) (lf 9003056024455457079316) (lf 918828891447050372)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 6510272585) (lf 7822338321638029361206) (lf 6510272585) (lf 6510272585)) (node (lf 8121131065) (lf 747687708499165220) (lf 8121131065) (lf 8121131065))) (node (node (lf 84023517546408279781031942) (lf 1144021519950659638) (lf 91267384410150) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 98967321215016) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 116561655005256) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 16845291588) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 1117010363385823299) (lf 140750776877126) (lf 88253503491431971867082756)) (node (lf 127007083520135) (lf 94563235004460) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 9298276029010826690656) (lf 7986798663) (lf 7986798663)) (node (lf 3490125) (lf 8559955857719852957704) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4765048839) (lf 918841536836894748) (lf 7305649321597894688782) (lf 4765048839)) (node (lf 4094009357) (lf 9150539909450900865052) (lf 4094009357) (lf 4094009357)) (node (lf 5436448841) (lf 138550143057966) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 1062934733740933134) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95668115988618) (lf 94568939257900) (lf 1044917583901818902) (lf 95668115988618)) (node (lf 103915996881045) (lf 7822338308443889827870) (lf 103915996881045) (lf 103915996881045)) (node (lf 778267) (lf 136351656640566) (lf 778267) (lf 778267)) (node (lf 14020088513050675216444) (lf 140754334023716) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026205551422750854) (lf 139646432993344) (lf 108856349327416) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 7822320299542938452008) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 1144026463994495052) (lf 17248821469) (lf 17248821469)) (node (lf 3408159) (lf 1044949473161969744) (lf 3408159) (lf 3408159))) (node (node (lf 8412526037914533249156) (lf 16912769148) (lf 1099008059370274924) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 9150503889449974857772) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757233557544) (lf 747682759421771784) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375457) (lf 1153012773199069192) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 1153049057083326472) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 9150341751067296202780) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 9372062976718496792620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 140747891343368) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490266249) (lf 900809546275553310) (lf 8560181040999756775438) (lf 13490266249)) (node (lf 61026049777679) (lf 9150341752166807830558) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 9371864822732938641460) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 1130517865612050452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 107214061289518) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 100617260679318) (lf 9371954882630858309662) (lf 100617260679318) (lf 100617260679318)) (node (lf 8389402717) (lf 136347495546944) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099197104318) (lf 16844881976) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832345229) (lf 116559171977294) (lf 1044943972181000260) (lf 14832345229)) (node (lf 17114325175) (lf 9371909852132142661672) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1144037459110920270) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1071986464089030764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3219847) (lf 936825693676175372) (lf 1089541)) (node (lf 7046897705) (lf 98966515908636) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 954858784151830574) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 936833944040112140) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5167620109) (lf 13087522846) (lf 7305649324896429572116) (lf 5167620109)) (node (lf 532527) (lf 7527055295275178770462) (lf 532527) (lf 532527)) (node (lf 47834326425623) (lf 9372080995515052818484) (lf 47834326425623) (lf 47834326425623)) (node (lf 113039213253971786519593014) (lf 137998776172566) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 14295408773) (lf 100066497511478) (lf 8781587017975575740452) (lf 14295408773)) (node (lf 1007679) (lf 9297933724652820332584) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 17046683712) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 138001997414468) (lf 3260675) (lf 3260675))) (node (node (lf 1843357) (lf 963886881576763476) (lf 140753461166148) (lf 1843357)) (node (lf 97926681115943860034904130) (lf 810742496161595436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 9298276022413756923988) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 7305541231908302716936) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 756694358065217564) (lf 666610813934665742) (lf 11074183301)) (node (lf 11611234443) (lf 7822320292945868685340) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556239) (lf 11677581358) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654017663150) (lf 747682759824424974) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1171471) (lf 963862685005709347) (lf 738672806019235862) (lf 1171471)) (node (lf 64324987412501) (lf 9150404802561591132190) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967253) (lf 954863182198456374) (lf 8120967253) (lf 8120967253)) (node (lf 17181909236) (lf 137999715696676) (lf 17181909236) (lf 17181909236))) (node (node (lf 10671546503) (lf 116559171977280) (lf 1044926379994939430) (lf 10671546503)) (node (lf 2056347) (lf 7822239234749645635624) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 117661166649416) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 936857584546742342) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044026257412) (lf 15033720928) (lf 1153049061915164752) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 11543248940) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 9372081032898448162936) (lf 15638257863) (lf 15638257863)) (node (lf 3457359) (lf 7674521149379438624776) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 954870333855924252) (lf 738668412133474318) (lf 13355786375)) (node (lf 130303739125901) (lf 9150548916650155622428) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329734856) (lf 8264961099116549947444) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329300533) (lf 137998239711246) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 122893) (lf 94568939372588) (lf 1044917583901917206) (lf 122893)) (node (lf 846776247694688404) (lf 9298077834343338311710) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 954873077803057216) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 137999849914406) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1220745) (lf 963880284506996808) (lf 17180426296) (lf 1220745)) (node (lf 12684992669) (lf 9298059825442386935848) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 9371900864724097204300) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 1071971070926241872) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120685952419553314) (lf 17046683715) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 1008900880974069804) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 85221278515208) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539297) (lf 1044909887320424456) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 6051171644292049518604) (lf 1335429)) (node (lf 2751782921) (lf 7527046286976412385308) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1130484879725854732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885787659) (lf 89620801503262) (lf 8781587005880947834894) (lf 2885787659)) (node (lf 131403384938639) (lf 774706001621647390) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 1135006070466002996) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150688575524852891828) (lf 1130533258775068692) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29139004465171) (lf 13087653934) (lf 1044925280483213348) (lf 29139004465171)) (node (lf 66524279136309) (lf 9298275992726942973982) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820701) (lf 1008922871206674496) (lf 6241820701) (lf 6241820701)) (node (lf 141304358969569) (lf 138002668585016) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10551816850382935736334) (lf 123158389325902) (lf 140750776483908) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 138549740404776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1135043453861691470) (lf 7315726437) (lf 7315726437)) (node (lf 3309881) (lf 129750291808283) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 936825693676273676) (lf 4630585349)) (node (lf 128104447402149) (lf 100066027552796) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629901) (lf 1135002771931004974) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1062934733606715404) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 1135014319085289502) (lf 936830091722686484) (lf 112710479093899)) (node (lf 532521) (lf 95668115193886) (lf 532521) (lf 532521)) (node (lf 999917328870719638) (lf 12214337590) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1130531059885998102) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 963877534855512118) (lf 1153049058962374692) (lf 117110136348821)) (node (lf 1548459) (lf 7379481348182792060968) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 7896125307828606435400) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 138002668585028) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 14228676692) (lf 8781587036667273412678) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9297969755648862617644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 6124958618387998687240) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 878296495806578716) (lf 675618013189423118) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364581849158054887438) (lf 9150539919346505515054) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7986913395) (lf 137998239203342) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301854223) (lf 11275624488) (lf 8560027923010472411158) (lf 5301854223)) (node (lf 64324987297813) (lf 963857187447767070) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956272724) (lf 1144014369366589494) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1024123) (lf 1044925283906158628) (lf 1024123) (lf 1024123))) (node (node (lf 14429642887) (lf 524323) (lf 1153030367398641702) (lf 14429642887)) (node (lf 4362575917) (lf 9371765736944066543656) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 136352864600136) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 1062958374113345606) (lf 3326231) (lf 3326231))) (node (node (lf 99517145063557) (lf 1135030262339436640) (lf 1153052360450097232) (lf 99517145063557)) (node (lf 44535120453701) (lf 7527172396562072010796) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130480481410842632) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 738665109437841416) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 78069889433614) (lf 11208417415)) (node (lf 1062952877763674276) (lf 136349911810076) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123159329734856) (lf 954862082686713908) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320661) (lf 1130485979774369812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 663567) (lf 954857689941966892) (lf 1153030366324899862) (lf 663567)) (node (lf 9002857884217955877012) (lf 10603839518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1117002666804314176) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345000124) (lf 1130517866820010022) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253979) (lf 13423370312) (lf 108859570569272) (lf 253979)) (node (lf 1564735) (lf 7896125290236420390952) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 138552156323916) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 114359612129360) (lf 3260709) (lf 3260709))) (node (node (lf 96218610196615) (lf 1144052856904466556) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035271) (lf 1144008871808450604) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 936833943771676680) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260771) (lf 1044909887320522760) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 1152999579327774732) (lf 1335431)) (node (lf 57727112241161) (lf 9371720694350722990108) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 7896026214343152943150) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 747682759690207244) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 954849988058832926) (lf 1062927585304739854) (lf 11476770955)) (node (lf 1071952929991475342) (lf 94568603549726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134154714497172) (lf 9298113875234985246772) (lf 134154714497172) (lf 134154714497172)) (node (lf 69827109511255) (lf 137998642364436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312403) (lf 1008913530995081268) (lf 1062939679261229092) (lf 10537312403)) (node (lf 35737953542185) (lf 6715389554328785485864) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 1144030862041055296) (lf 15101305045) (lf 15101305045)) (node (lf 1157564759124410592) (lf 138004547862584) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10671546511) (lf 1597518) (lf 1098992666072973380) (lf 10671546511)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9150548947436481200212) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 140754334613612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 8707800028486463782924) (lf 2483200005)) (node (lf 127554691580068) (lf 900805692213428252) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132620) (lf 109962840309806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 1098963530625744908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552835717) (lf 774711505823563816) (lf 1153030366190682132) (lf 112711552835717)) (node (lf 12148170899) (lf 6715425577628246376478) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 109963377180726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440295481) (lf 1130537656955863062) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 47832447049751) (lf 13087719478) (lf 91264028966950) (lf 47832447049751)) (node (lf 1564843) (lf 6715425583125804515368) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 963880277192065096) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 138004547862596) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1044943973120802886) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 100067101294636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 9372062999808240975958) (lf 7047274535) (lf 7047274535)) (node (lf 3293515) (lf 7674485120582419595272) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617368583) (lf 89620667170844) (lf 1153003977508569102) (lf 2617368583)) (node (lf 59926403964965) (lf 10469621788) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 9298122879135705120814) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126034063570387122) (lf 1130512367651176462) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 96217938911367) (lf 1144021519011135528) (lf 8560036930209727168534) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 1144001175226941470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778333) (lf 9298113876334496874550) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 1071946881670430756) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145171) (lf 136347495456832) (lf 1153035864956862502) (lf 118209782145171)) (node (lf 4094074909) (lf 1134999473396121640) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 954875276826361932) (lf 15101321425) (lf 15101321425)) (node (lf 3473693) (lf 1130537660177088582) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 16643981347) (lf 1062977063327989864) (lf 125906229502117)) (node (lf 5436416071) (lf 9150485875051465343020) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757368004648) (lf 1130484879457419272) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391835) (lf 747672309497905160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1098956382189060110) (lf 1122313)) (node (lf 1062952877763625100) (lf 9372062967922403770396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 1135006070465888308) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028069) (lf 1130494775867523092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 663561) (lf 13087637548) (lf 1044917584841736214) (lf 663561)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 954875276826345536) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529086) (lf 1130533259983028262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 112155421147203) (lf 1098992666072973368) (lf 1269899)) (node (lf 8523358271) (lf 11274928168) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 9372081008709192351820) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 140754334384208) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 9150296715071022415900) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557309112518) (lf 9298113870836938735660) (lf 127557309112518) (lf 127557309112518)) (node (lf 1117020816129196200) (lf 1062934733338279944) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3228009) (lf 8560181037701221892104) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 1153035862943596552) (lf 286725)) (node (lf 8486322024707295297670) (lf 7527028272577902870556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557309112456) (lf 136350985551916) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 1130537656016338952) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 819744752982736926) (lf 1044913185855406094) (lf 11342520453)) (node (lf 7449468967) (lf 756691603112132638) (lf 7449468967) (lf 7449468967)) (node (lf 8929188018558074372242) (lf 918833285265195060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 891797948303196180) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12013707411) (lf 900827139535339566) (lf 747687701855387684) (lf 12013707411)) (node (lf 855784546461073558) (lf 9150548917749667250206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 116553870327872) (lf 1810525) (lf 1810525)) (node (lf 1153061709118554334) (lf 137999850324006) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10478164998020038606860) (lf 13691543628) (lf 140753863868472) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 14362001486) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 1130537662458789992) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3342711) (lf 7674584201973245181964) (lf 1335443)) (node (lf 57728185999397) (lf 9297942725255005323292) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 900815587818078254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 137998105083916) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 8559964871516177481748) (lf 7453250302387237781643)) (node (lf 385069) (lf 6715398556030482104350) (lf 385069) (lf 385069)) (node (lf 7986667591) (lf 136351522422836) (lf 7986667591) (lf 7986667591)) (node (lf 69826975162455) (lf 85222217941014) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147990677) (lf 100066497396790) (lf 891802894092255268) (lf 12147990677)) (node (lf 11511308769138242404392) (lf 7822194198753371848744) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14832803997) (lf 1144037459110920256) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 17181925432) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 139646433083459) (lf 140753058463812) (lf 8191210140077751713934)) (node (lf 42336097181701) (lf 810742495222071340) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 136353669906516) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 17181925494) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 1153055654421626892) (lf 11074084997)) (node (lf 1400875) (lf 1116978477548437532) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 954858784151945262) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017663206) (lf 698140415144149006) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918828892453707914) (lf 900827139132686376) (lf 1044916485330108436) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 9150395795362336374814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967255) (lf 112162400469046) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 90170355810340) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546515) (lf 112161125400640) (lf 140748628885542) (lf 10671546515)) (node (lf 2056371) (lf 819747495453573160) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 9150539933640156676168) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 17181139012) (lf 3408145) (lf 3408145))) (node (node (lf 88255274414894044227608610) (lf 1117010368419266646) (lf 8707908152260916215888) (lf 88255274414894044227608610)) (node (lf 127008023044231) (lf 954857684640202796) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 138555109113976) (lf 7986798631) (lf 7986798631)) (node (lf 3539277) (lf 1153002877594271752) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9597689991) (lf 89620667285532) (lf 7674584203072756809742) (lf 9597689991)) (node (lf 7315234829) (lf 9298113862040845713436) (lf 7315234829) (lf 7315234829)) (node (lf 6510223437) (lf 139649654702126) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867061) (lf 1071941932995690510) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95668115988614) (lf 900827139401121836) (lf 82471291387926) (lf 95668115988614)) (node (lf 134702859460773) (lf 8265060166213724373022) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 138550679928886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 91269867438118) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237141) (lf 109956397858883) (lf 114354578554936) (lf 1237141)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 116561923440716) (lf 17248821457) (lf 17248821457)) (node (lf 3440927) (lf 1130531063778312272) (lf 3440927) (lf 3440927))) (node (node (lf 8412526040113556504708) (lf 16912449603) (lf 140753327013996) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9298077842039919706156) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 1130494775062216712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 74771354550280) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1062924286769856520) (lf 1106053)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 9372080991117006307372) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 140754333794312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900812293645844612) (lf 900806791725080606) (lf 891790799464349710) (lf 900812293645844612)) (node (lf 96218744414351) (lf 9371702681051725103134) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433477) (lf 954862082686828596) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618513108) (lf 1044920335634071572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 963865988708352046) (lf 90164517339172) (lf 14161436819)) (node (lf 104465886920854) (lf 136350046027806) (lf 104465886920854) (lf 104465886920854)) (node (lf 6510321693) (lf 138546787237952) (lf 6510321693) (lf 6510321693)) (node (lf 1148555359906676926) (lf 108862053597240) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 121506572181645) (lf 116553870327875) (lf 1062958370958917700) (lf 121506572181645)) (node (lf 12819226783) (lf 123156577386536) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 16643981390) (lf 1990819) (lf 1990819)) (node (lf 3178809) (lf 1130534364192292972) (lf 3178809) (lf 3178809)))) (node (node (node (lf 872488965) (lf 3375485) (lf 1044912086343680012) (lf 872488965)) (node (lf 7046766601) (lf 819740898383806492) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 1008901980485582894) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 1130517865075179532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5167751181) (lf 1116979577060089886) (lf 7674584206371291693076) (lf 5167751181)) (node (lf 4362444841) (lf 783713201815928862) (lf 4362444841) (lf 4362444841)) (node (lf 65426781003799) (lf 918834384642506806) (lf 65426781003799) (lf 65426781003799)) (node (lf 113039213253971786519461942) (lf 891797948437413910) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 14295670933) (lf 954863187500105782) (lf 936838890366042148) (lf 14295670933)) (node (lf 94905178124558540946620442) (lf 9371720700947792756776) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9298167940976408625308) (lf 1135043453861691456) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3285391) (lf 114354578554907) (lf 3285391) (lf 3285391))) (node (node (lf 15033680028) (lf 1008922877850550356) (lf 140753863868484) (lf 15033680028)) (node (lf 97926090784102505085681668) (lf 7822230229749414133804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 9372062998708729348180) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 7674476113383164837896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 738671712145571973) (lf 878294296783290396) (lf 7674512145478718750734) (lf 738671712145571973)) (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 61029271330887) (lf 1116988373153202222) (lf 61029271330887) (lf 61029271330887)) (node (lf 139654017630382) (lf 1130494775464869902) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2080497675) (lf 963877533915988008) (lf 738672806824542230) (lf 2080497675)) (node (lf 31339638464533) (lf 918821190502973470) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120868937) (lf 12214452278) (lf 8120868937) (lf 8120868937)) (node (lf 16712106216) (lf 891802896575283236) (lf 16712106216) (lf 16712106216))) (node (node (lf 12282224791) (lf 116553870237760) (lf 140748628983846) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 7896026211044618059816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 9150548940839411433544) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 1130517868967493702) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 15033172035) (lf 8781713142954398154832) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 1116987273641459756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 85221681618958) (lf 15638257831) (lf 15638257831)) (node (lf 3539279) (lf 8559964864919107715080) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134610055) (lf 963877533110681628) (lf 747675607227482126) (lf 10134610055)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027423944) (lf 100067638165556) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 140747891392526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435940877) (lf 94563235029036) (lf 140747555242006) (lf 5435940877)) (node (lf 1098981675319574692) (lf 9371864810638310735902) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 963880277192015936) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 891803996086911014) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10067542152) (lf 1008916280780783688) (lf 936857579513495608) (lf 10067542152)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 117661435084876) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 1130534362313244752) (lf 3178789) (lf 3178789))) (node (node (lf 88859811084653856798556166) (lf 17047249022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 11543363628) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 137997836648456) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162467) (lf 140746615619592) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 639588116658765836) (lf 1597573)) (node (lf 7046766631) (lf 7822194192156302082076) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 98967723868206) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590572) (lf 698140415009931276) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5033287691) (lf 86866653634590) (lf 936826795738136590) (lf 5033287691)) (node (lf 131404458745999) (lf 774706002561171486) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283858) (lf 1144013269854961716) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298262528114529304756) (lf 1071941933398343700) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 1144021519413788718) (lf 891802890871013412) (lf 46732801187861)) (node (lf 35737953558569) (lf 9372062969021915398174) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369933) (lf 14227767360) (lf 8389369933) (lf 8389369933)) (node (lf 141304224751841) (lf 127553751547960) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10551960965571011592206) (lf 639011) (lf 1044949469739221060) (lf 10551960965571011592206)) (node (lf 565315) (lf 139649252048936) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1144050653250650190) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 129752774918252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1044912086343778316) (lf 1409392645)) (node (lf 128104447402121) (lf 9150404801462079504412) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298815690) (lf 1144009971319963694) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438324303) (lf 1130533258238197772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835723) (lf 1144003926154002462) (lf 936830091722784788) (lf 112711552835723)) (node (lf 1466419) (lf 9150368773764572102686) (lf 1466419) (lf 1466419)) (node (lf 122060220809366) (lf 1116992771199598646) (lf 122060220809366) (lf 122060220809366)) (node (lf 8121147509) (lf 1062934734277804054) (lf 8121147509) (lf 8121147509))) (node (node (lf 117110136283269) (lf 1008913531129298998) (lf 1062939679932645412) (lf 117110136283269)) (node (lf 1548443) (lf 783718699374067752) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 112163608428616) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 127553751547972) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 1117009263874179139) (lf 9002947965552190685254) (lf 417827)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 136353804124246) (lf 7449944167) (lf 7449944167)) (node (lf 3260743) (lf 639585917635510280) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 878297595318222876) (lf 7305586271203111387150) (lf 2617319431)) (node (lf 1417261) (lf 112160655638556) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 9298113871936450363438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 85221681168398) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 11274838056) (lf 738672810179985430) (lf 5301985295)) (node (lf 93089501971846011145191444) (lf 1008893184392560670) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549304248285167688) (lf 8265096208204882935862) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1040507) (lf 1130531060825522212) (lf 1040507) (lf 1040507))) (node (node (lf 14429905047) (lf 1335360) (lf 8560226090190170095654) (lf 14429905047)) (node (lf 4362575901) (lf 1008898681950699560) (lf 4362575901) (lf 4362575901)) (node (lf 6510321745) (lf 138551887888456) (lf 6510321745) (lf 6510321745)) (node (lf 3375389) (lf 1130533262130511942) (lf 3375389) (lf 3375389))) (node (node (lf 125906229469349) (lf 1135030264486920288) (lf 1098992666207486032) (lf 125906229469349)) (node (lf 4899528773) (lf 7822320301741961707564) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 698136016694919176) (lf 1908841) (lf 1908841)) (node (lf 3293529) (lf 7674584199774221926408) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 891790796243009550) (lf 13355901063)) (node (lf 1062944631225090188) (lf 138548935098396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1008905279020466228) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 738675560972320788) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 106505) (lf 954857684640227372) (lf 936831193784647702) (lf 106505)) (node (lf 1098981675319459988) (lf 1116979577060179998) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 1135017065582231616) (lf 2056415) (lf 2056415)) (node (lf 9445872513899808129212) (lf 1044926383417786406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286299) (lf 1117002671837872200) (lf 140750776483896) (lf 1286299)) (node (lf 4362592311) (lf 112161460944936) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 139651667968076) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 138002668896336) (lf 3309861) (lf 3309861))) (node (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614601) (lf 7896161321232462676012) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 1130517864806744072) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342691) (lf 74774710091784) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3228023) (lf 666609714423037964) (lf 1597575)) (node (lf 3825541157) (lf 783712101364776988) (lf 3825541157) (lf 3825541157)) (node (lf 59929625468997) (lf 8264961095818015064110) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307900154029) (lf 1130494775330652172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 954870333990141982) (lf 1098956382323769358) (lf 13624254603)) (node (lf 1071961176664260750) (lf 9150359766565317345310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 9371900851529957670964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511223) (lf 738675561106538518) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147925139) (lf 12080021539) (lf 140748494766116) (lf 12147925139)) (node (lf 66524816023605) (lf 774711499179786280) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305037) (lf 14362001472) (lf 15101305037) (lf 15101305037)) (node (lf 141304291885280) (lf 138004682096696) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14966579351) (lf 136347495546947) (lf 114357128790084) (lf 14966579351)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 9298122900026426048596) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 1130537662861443182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 9002947933666353479692) (lf 4630683653)) (node (lf 1044928033423917192) (lf 918820090991345692) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 9298059828740921819182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438094895) (lf 1130537656284774412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552966797) (lf 783718705078321192) (lf 8560226080294565445652) (lf 112711552966797)) (node (lf 16308936883) (lf 810734798640676894) (lf 16308936883) (lf 16308936883)) (node (lf 6510272597) (lf 9150485880549023481910) (lf 6510272597) (lf 6510272597)) (node (lf 8121147449) (lf 85222218448918) (lf 8121147449) (lf 8121147449))) (node (node (lf 47832446984199) (lf 1116999922186387510) (lf 891803990382542886) (lf 47832446984199)) (node (lf 1564827) (lf 7379508369780556333096) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 13422411848) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 130852286480452) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 14362001443) (lf 1153049061244076102) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 9150404810258172526636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 136354475212896) (lf 7986864231) (lf 7986864231)) (node (lf 3375437) (lf 8559928836122088685576) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764852231) (lf 85766403784732) (lf 6125057700878335901710) (lf 4764852231)) (node (lf 59926403964941) (lf 1116978477548552220) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465229) (lf 123156980039726) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 936833944174329870) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 1153012774138593302) (lf 783713206178758790)) (node (lf 99517816152213) (lf 109961766567966) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 117659958689846) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 1130534359360454692) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488007) (lf 138546787147840) (lf 1044926380934758438) (lf 100615985488007)) (node (lf 8389107765) (lf 1144006672785080360) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 13690847308) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 138001997807686) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436549) (lf 16644333688) (lf 1153055660595642472) (lf 125906229436549)) (node (lf 7047028807) (lf 918828887218683948) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 698140414741495816) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 7305658325498614562824) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4899282953) (lf 756694358199435294) (lf 78073244876814) (lf 4899282953)) (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1144013269854847028) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028053) (lf 85222083723284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1225023080049508360) (lf 819750800632234030) (lf 1153049058022850582) (lf 1225023080049508360)) (node (lf 65424767508503) (lf 9150539910550412492830) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 13690830912) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 1071947981182058534) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1286173) (lf 954875276826345539) (lf 140751447654456) (lf 1286173)) (node (lf 4228309023) (lf 1144006672785195048) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 14227767374) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 1062977065811017832) (lf 3260711) (lf 3260711))) (node (node (lf 127005875364007) (lf 9297870667660967264284) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362699792520) (lf 9371900847131911159852) (lf 114362699792520) (lf 114362699792520)) (node (lf 1117020815994978472) (lf 1130533257969762312) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260777) (lf 1153030365385375752) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 9003056017858387312648) (lf 155655)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 138550008840236) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 85221278924808) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 878301993499017246) (lf 140747018371086) (lf 13490004101)) (node (lf 7449468943) (lf 7822176178857304195102) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 7822338320538517733428) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1130512368053829652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 7305658340891777351716) (lf 14161191059)) (node (lf 104465887019174) (lf 9371909846634584522782) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321749) (lf 123151745400896) (lf 6510321749) (lf 6510321749)) (node (lf 1153061709118554302) (lf 140754334040102) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 85837127663780156267462668) (lf 13690830915) (lf 17180835896) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 117659019165736) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1144031961552699470) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 138004279509096) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8560027917512914272268) (lf 1597587)) (node (lf 57727112224777) (lf 810733699129049116) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 918829986595995694) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598604) (lf 891797947766325260) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1155085) (lf 10940039198) (lf 1153003977911222292) (lf 1155085)) (node (lf 4362461225) (lf 783713200876404766) (lf 4362461225) (lf 4362461225)) (node (lf 5839052823) (lf 138550545711156) (lf 5839052823) (lf 5839052823)) (node (lf 69826975162423) (lf 137998776074262) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14295474325) (lf 900819991971561526) (lf 1153030367264423972) (lf 14295474325)) (node (lf 516157) (lf 94569274638376) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 16643981376) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 108862053597252) (lf 3195139) (lf 3195139))) (node (node (lf 1302685) (lf 963886879429279828) (lf 1099008059235991620) (lf 1302685)) (node (lf 55531042086981) (lf 7379508371979579588652) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 138552693194836) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 5239505895649074839560) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 734173611149213724) (lf 140746884562956) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1134992876326354972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 963865983540903982) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 1130485979371716622) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980775231620) (lf 918841537642201128) (lf 1062930883839623188) (lf 7527046286980775231620)) (node (lf 1482805) (lf 819741997895434270) (lf 1482805) (lf 1482805)) (node (lf 8120885321) (lf 9298077847537477845046) (lf 8120885321) (lf 8120885321)) (node (lf 141303956283625) (lf 137999715598372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 10939383872) (lf 891803990382641190) (lf 12282159251)) (node (lf 1400987) (lf 7379517376979811090472) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 9298113886230101524552) (lf 17114603743) (lf 17114603743)) (node (lf 3457297) (lf 17180876868) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 8781695128555888640080) (lf 88255274378863047984037892)) (node (lf 1035945575462789314) (lf 963864884029161516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 139654620758136) (lf 6912794663) (lf 6912794663)) (node (lf 3359055) (lf 6124994647185017716744) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 85767142006812) (lf 8560027918612425900046) (lf 10134560903)) (node (lf 59926403915789) (lf 9371900838335818137628) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 819754093462863924) (lf 6510223433) (lf 6510223433)) (node (lf 66528305913909) (lf 1130534357884059662) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206178758790) (lf 918828892922937388) (lf 140747555143702) (lf 783713206178758790)) (node (lf 134702859460757) (lf 112160789856286) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 139650191573046) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 137999849816102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659209) (lf 954873085252239432) (lf 127550328700984) (lf 10134659209)) (node (lf 12685058205) (lf 8265042157312772997160) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 9150539935839179931724) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473695) (lf 1062963871671484496) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 16913031292) (lf 140753863884916) (lf 1368103)) (node (lf 7047028805) (lf 9371864818334892130348) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915945) (lf 85221278416904) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490145) (lf 891787497708126216) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 1153055654153191432) (lf 1138821)) (node (lf 57727112241189) (lf 6641602571436743295004) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 810743595673223214) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 698136016963354636) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 900827138461597726) (lf 1153030365788028942) (lf 1138699)) (node (lf 131403384971407) (lf 6420241643651337650206) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 12080234548) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040563618513076) (lf 1130531059751780372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 891802890870915108) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 138549069316126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241820749) (lf 139646433083456) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002361) (lf 138001997414456) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8117414155484147122316) (lf 117653516173379) (lf 1098987168514752580) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 16912449614) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211577) (lf 1099008061853302892) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1062926485121597452) (lf 1409359877)) (node (lf 57728185999369) (lf 7822239228152575868956) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510062301325) (lf 11677466670) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298226494919463764140) (lf 1044920335097200652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217805837) (lf 1116999920575774750) (lf 8560027921910960783380) (lf 42334217805837)) (node (lf 368681) (lf 7822203200455068467230) (lf 368681) (lf 368681)) (node (lf 65426780905495) (lf 954863182198341686) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 1130512368188047382) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99516339626117) (lf 954863182198366262) (lf 8707908128071660404772) (lf 99516339626117)) (node (lf 1564861) (lf 6715398561528040243240) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1144050653250650176) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 114359611818052) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 14228414548) (lf 8560226107782356140102) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9372081013107238862932) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 1152998479547695112) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 6051207674188580175886) (lf 1105927)) (node (lf 11745452171) (lf 9150485866255372320796) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 1144009971320078382) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 85221681070094) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080497671) (lf 1008913530189774888) (lf 7305649325995941199894) (lf 2080497671)) (node (lf 64325255864357) (lf 86866653610014) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967241) (lf 1116992771199713334) (lf 8120967241) (lf 8120967241)) (node (lf 17181909224) (lf 1130512369127571492) (lf 17181909224) (lf 17181909224))) (node (node (lf 14429708439) (lf 117653516083264) (lf 7674737338654227218470) (lf 14429708439)) (node (lf 1548349) (lf 100066832859176) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 9298122893429356281928) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 1044943975603830854) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 15033983072) (lf 9003074071839315427408) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 1135001672419377196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 129752774959212) (lf 16040911047) (lf 16040911047)) (node (lf 3178841) (lf 1153003977105915912) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 7674593210272011567118) (lf 11208351879)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034097868) (lf 900818886352961588) (lf 15034097868) (lf 15034097868)) (node (lf 112434528969722038816768052) (lf 140754333843470) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 122889) (lf 107213927071788) (lf 7674737329858134196246) (lf 122889)) (node (lf 1098981675319574676) (lf 954849988058923038) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 1008916274136809536) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 1130512369261789222) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 13422362659) (lf 1044943972181000248) (lf 1269787)) (node (lf 16980091037) (lf 918826688195428392) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 123158993305676) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 1098992668690514000) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120682653817520134) (lf 1135043458626453624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416009) (lf 1116987273641574444) (lf 5436416009) (lf 5436416009)) (node (lf 128108474212521) (lf 891797947497889800) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195235) (lf 891787497708224520) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 7305550241306580729868) (lf 1138823)) (node (lf 31338833174537) (lf 94568469331996) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 7379517380278345973806) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 738675560435449868) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5033517067) (lf 107212987547678) (lf 1153035863346249742) (lf 5033517067)) (node (lf 855780147877691534) (lf 7822194193255813709854) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120960574963860) (lf 8265096207105371308084) (lf 120960574963860) (lf 120960574963860)) (node (lf 9298276040562678857908) (lf 1130534358286712852) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182836931262867980292) (lf 900827139937992756) (lf 936838887815807012) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 6420241649148895789096) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241755165) (lf 1117009263874179136) (lf 6241755165) (lf 6241755165)) (node (lf 1157564759124410592) (lf 138004279394360) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10551960982613777399830) (lf 1335374) (lf 1062963868517138500) (lf 10551960982613777399830)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1144052852273938510) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 129750627434604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 7674737324360576057356) (lf 2483134469)) (node (lf 128104447385737) (lf 9297978754052024352796) (lf 128104447385737) (lf 128104447385737)) (node (lf 990906280989769868) (lf 900815588220796974) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438324271) (lf 1071941932861472780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 1144001175226966046) (lf 1044916484390289428) (lf 95118293049477)) (node (lf 3691421747) (lf 9297942726354516951070) (lf 3691421747) (lf 3691421747)) (node (lf 118211594469526) (lf 1144014369366474806) (lf 118211594469526) (lf 118211594469526)) (node (lf 66528440393785) (lf 1071941933532561430) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7822230220957683957892) (lf 12215148598) (lf 1153055656032239652) (lf 7822230220957683957892)) (node (lf 2056381) (lf 95668786282536) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 9371864833728054919240) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 138004279394372) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1117009268907638868) (lf 936857582063714374) (lf 1351843)) (node (lf 47834058006599) (lf 7527091331768779194412) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 138552827412566) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 639585918440816648) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 7674521152677973508110) (lf 4764803079)) (node (lf 3020251173) (lf 9150503880653881835548) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929432590) (lf 9371900848231422787630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 137998239301646) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863667727) (lf 13087604776) (lf 1153011674626949142) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 10603724830) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956272712) (lf 116560447045686) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2072827) (lf 1062939682415673380) (lf 2072827) (lf 2072827))) (node (node (lf 100615985488019) (lf 548928) (lf 8707800042780114944038) (lf 100615985488019)) (node (lf 8389140541) (lf 11274813480) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 139651399532616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 1071965573368102982) (lf 3391773) (lf 3391773))) (node (node (lf 125905424130181) (lf 1144037461594194016) (lf 1153055658985029712) (lf 125905424130181)) (node (lf 57729259987013) (lf 8265042159511796252716) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1130481580922486792) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342681) (lf 1153011673687425032) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13356032135) (lf 1116999920441557020) (lf 936826793187803150) (lf 13356032135)) (node (lf 1062952877763674252) (lf 139648446742556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 12080119860) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1130493676355878932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435924489) (lf 11543085091) (lf 1153035863883120662) (lf 5435924489)) (node (lf 1499191) (lf 1134993975838097438) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1144024264971190336) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 1130531060959739942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302683) (lf 1135017070347386952) (lf 1044949469739221048) (lf 1302683)) (node (lf 4362592303) (lf 9150503887250951602216) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 9298276018015710412876) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 140751447654427) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707719) (lf 711654507326717980) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 116559775957036) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 1044920334828765192) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178857) (lf 140746615717896) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 6051207673089068548108) (lf 1204363)) (node (lf 2751766537) (lf 7527055294175667142684) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 85221546852364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 963859941058854942) (lf 1153055654555844622) (lf 11476787339)) (node (lf 1071961176664227982) (lf 9297933719155262193694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283796) (lf 117659824472116) (lf 134155184283796) (lf 134155184283796)) (node (lf 66528440148023) (lf 1130493676490096662) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408787) (lf 12080930868) (lf 7674737337554715590692) (lf 14295408787)) (node (lf 66524279119913) (lf 7379472340983537303592) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 1117010363385823296) (lf 16980386013) (lf 16980386013)) (node (lf 141304291852512) (lf 138005084799032) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 12819095695) (lf 136352529055822) (lf 140751447654468) (lf 12819095695)) (node (lf 1663171) (lf 95669054717996) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 9371909876321398472788) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 138004682162286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 936825696226508812) (lf 4630814725)) (node (lf 1044928033423917192) (lf 85767141982236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472298815628) (lf 9371846805035894243374) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13503516619794991923246) (lf 137998105493516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907278172292) (lf 878297596123529256) (lf 1153035863748902932) (lf 774704907278172292)) (node (lf 12282388627) (lf 7527082316872943042590) (lf 12282388627) (lf 12282388627)) (node (lf 5839167561) (lf 9371846809433940754486) (lf 5839167561) (lf 5839167561)) (node (lf 8121131113) (lf 137998776582166) (lf 8121131113) (lf 8121131113))) (node (node (lf 10256777031044682629126) (lf 1135014320695902262) (lf 936839987327336486) (lf 10256777031044682629126)) (node (lf 2056383) (lf 7822230227550390878248) (lf 2056383) (lf 2056383)) (node (lf 8523604047) (lf 1135017065582280776) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 138004682096708) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 14362001475) (lf 9003074066341757288518) (lf 1351717)) (node (lf 127008023060679) (lf 9297978762848117375020) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 138553498501216) (lf 7449927751) (lf 7449927751)) (node (lf 3391821) (lf 1152999579059339272) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 900827138327379996) (lf 738668407972724750) (lf 2617434119)) (node (lf 3020201997) (lf 1144000075715428380) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 9150593962542034059310) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 1044920335231418382) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86871016292486) (lf 878297596391964716) (lf 891795194289520662) (lf 86871016292486)) (node (lf 134702322573477) (lf 9298059819944828796958) (lf 134702322573477) (lf 134702322573477)) (node (lf 778315) (lf 123157516910646) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1130537657895387172) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 138551552344128) (lf 1153049059096592422) (lf 118209782210711)) (node (lf 4094009373) (lf 7527172394363048755240) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 1117004865827618892) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522845) (lf 140750777180230) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113757855906) (lf 16643981379) (lf 140753058578536) (lf 8412526040113757855906)) (node (lf 4899528713) (lf 7822338316140471222316) (lf 4899528713) (lf 4899528713)) (node (lf 108807751456828358694338600) (lf 738675560167014408) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539291) (lf 7674593206973476683784) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205152082650513412) (lf 774708756708950046) (lf 140747018272782) (lf 9740205152082650513412)) (node (lf 3154468879) (lf 6346436652957855711262) (lf 3154468879) (lf 3154468879)) (node (lf 16309215443) (lf 7822320306140008218676) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 137998641856532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 878301994572759086) (lf 1062931983351250966) (lf 1204243)) (node (lf 65424633258007) (lf 9298113863140357341214) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 1117004865827602496) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 1130534359494672422) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478020865789331144716) (lf 954875284275494988) (lf 140753058463800) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 7896161319033439420456) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1117009263874179150) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 1130533264412213352) (lf 3309863) (lf 3309863))) (node (node (lf 127005338427527) (lf 6346436651858344083484) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044949476249747592) (lf 117659287601196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 1071941932593037320) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 8560226073697495678984) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p37063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac42b786aca6eb00cc9a953738362171418081eea6e306c42e381eea6df0a0c0f6536d84fa039a9b5c7b726c207b29b4c29322554d9e1cb85c3094a0ef2997c2f90d820b44966932ea6bb16ec17c86c5265e4bc49ae53658e7601fa9b1d25f0f614d863f0877ea6bf13cc21a535d8b26177a9add2e30fed4d6614281eca6af18a49aac5850d194d4e1ca85a1091a0ec225cc0ef20ca066c25c535181de419225cc0ef2616419225bc4b709e212e29a7c07724fd4d3623c84b4a69705ac8565349891e0ec29a3d33b267a05029a2c0530282000c03f534383124c429a0c301265d4cfe1cb83bd027e4cf699287b4a677170c25783bca6734c7c02b93378ffe4cd603f830d8fc21d02185c30b06720c32999c041262d4b4e0d792d2a6631a3415e8630a65f06c499652f98362085c0f692f900fd4cb62dd805f03dd0f1e1ce83c6a65706c408082f903de4ca60a093278efa4c96408875085eb01c41e542f185ea0cc4178525d80ee49725d9c14f0a9a12d234bc1270a4a1262348c35706a20d4c5d946318d2e15dc348462d8c6215d4316532388d2147421f53218cca199c68c531f8b72177a98ec099017d4b3e16792cea6370e1c18251c98b1a00a28bdd17b239245ec8bb51c98d864722133c7991001071e0d7803704ce071a8bdc6c50d7e45ea98cc09901b94c5e04c80c2a62b0264014531381c2092c04c82788f17209c3c5531181320302987c17b02ea0302986c47b0cb54c2e04c80dea61306ec1258028a60f0bec0f753058036163a981c5c707770e5c1dd5301872e018c1de52ff8ee6205e4088816a5fb0ae41a652fb837217442c752f98c961cea3b7c76f25ef20ac39e52f58bba4bce0f692f18c961fda977c7af10521cea976c019254d4bae78f82cd1d314ba62e485f4839706bc92b81caa5cf0d541c952e5872a0eba1dcc39707714b8e41487aea5c30bec5a352df835e071a370c6d30dc14b7614b8648a5b717242f952d58db64b5296cc3950b2e0f941d752d78c9209241a652d58caa140a969c2cd0b3200ec0e452d18b2e0f9c2ef52cf8362017c17c81ed259b0c8c3bc88290f194b2e34586f2a59310242848420a58f053c2a681a48193153c1c8870a818b031400780c8a58b148421b52c38db2152c38452c182e60e0406b81988d0f1a1c33b858e86c30d8430986e4884f1f9c3f4879e8847108c26e8426a57f1b5c291867d0ded1ca60b8849103051bd629386f48e4f002c3948726a57b182420852bb8db21c24278865aa573155c37f92b790761f8a95ac38f0e194ace2d582330bed4ac62da85e0a55f16640e352ad87161c1a955c55303594aa62e682028e5b027c14680dc8e4b1e343c887250e5a20643fe86af0ad6177a953c01f01bd4a96160834ca547148421d52a185720c1a94fc56108de14a40d6528da52e1e3a3e9c72d0fa613521e7c39d02aa0f3a84cc175251941e683c90990d8a41f283cc6bd0d7241e2386c6d90e194a764088790a53711e4281524d85be0b941a64e67800e0004926474990561d22732ce671cca140a94cd2970ff11eae3f087aaa49b046492684d4a52f20ac3b752958336038a949c3f30eef172c94547318e621dda052c17b01494a4640887d2a51f028406f528d8a060cdc0c743c9873a0f22945c39d07954a262e792878ba60a6293fc39d24fd4a1616f85b10cae1a5293dc1cf00511d8693d8760a50718cc14e484188a21ccc3b347398e721d823e5c8410f954a063028644840b1b6410285d10e1949fe2e983caa4fb06e4102527b907a1f8a93cc11f025600a293bc249053949d629084968f8f14cc28684510e721f1a939c39d079d49c692c8556a4df0e742e983cea4db06e42e98204a4d714742348436a4d335bc3888d72a4cf20f43e3474b90221d2a403c81f100d49966df86251805498e28e8436a49b49343a452618dae1bd292fc82b0f4d49762e98202a4b71d5c3f247338e661f2a39cc7390fc6155a92cc82f0fc9495e3d587e10ee94956293843ca4a717c4202525189aa493e3d3924d90561f42925c789104e1d62924c2492431491e2f886ce8e0f1b6438352458f4e20ac3fc524382ee05ec06f52418cca0d74371523f8c0a18a2419c789104e20ca91ec249053117f6124862303a209ca2fdc5fb0ae617f291dc57f0b0a191291cc5730aea191291bc735106d48d6053860f245948ce41d882ca4430d6c910523186820a82917c1bb037a0d32916c24904ed48ae3bc88290f4948a61588bd8a44f103c28152258dae0db431286f68f431b4c3d0522380ca023400780dea4431b4c28c86650dc5487e9048392a43b1e743abc8310ead486e1b28249039a48642188272a433073490bc36504e11e1e4188786a42b0e7c1d08502a42702ec0ec8278a423044432e8498a41f0ae4906c24906ca0d32905c1710a32060a904c82f0f391e8628c86e28c9b1db4325c8290ef10396325857d0c99038e071801701c91cde39b87a0a40f1b5429f86fe8fdb1c943f6857090832054420520588f21262417c831105d480e03280dea4031e6c8ffc83d0ec147f642187698fd21da241dc83d107547ee0538276a3f30cc418351f786ca09ca3aec83b107a1e6a39ac7350eb947d605480ab17c547ce2998556a3e305c42868355030547be0b9853706f2065a8f6c40d086947ae6b8845b1b1947a630683470a05) (ReplayFast.packedGroup 6 0x3b4623c84b0840715bc0b4820290030514014456b87ce4d2213dc71f0cfa1c720f7c5bb03624cac0f742038ade080c03490d104f6018488f85d32516434413d8061223e15bc88b83d10406016483285d3222201a40dc808b27aa4da4100427b8ade080c03490ad0ad6174c3ca427584ea0ccc13d47a780be06c49c2932726591e061f38ed0840715bc868910900be080c2dd911104324f3c3d3456ba1a2080c88886c50ad644240d885bb04320be499687810f32200496891168ad715ac2b7927f215944b6035928a8ad715bc04581b9215a15bc88b839524ba0bdc101911121a21b1489685b7095215ac9a553d5840608ac362856f0b6a4d249a553d3807a3b4297ac21525e94f462e7928aa4ff01ac93f53bf8c0a189a907c387241d4eae0cd80dca7531e643c053a5845617723a0c2190e8142b62b7816b21594e46207843aa5e708540d892b1050a4bca97ac1b1050a4bd29b5d2f10bb944ae2a592b4a15b447c101911107ba42b49b590d1020244ac896536b82d215ba9a4c03d25a24914768532f84324cba9a3c2190d764c1c995d2f10bbd44ae1cb93469fab4efc0a04ed1872a165c9a44825806601fa3ebc3972755042e96a850302161212083c1070a051ebe0d8828b03d91e4e24983b1872a0ec23bcc1b103dd1d060d885bb27511c960d893b105164daa2b7cfd5225612843d7911f04060fc411685d51da24444121912d0e4a208c8848055274a4c1c3c087990add1c96888874102aa43422b7c6c50b6e1c943eb8801104a135426b92b10a0e15ba3a0c20307e208b40298741221206c42dd93a503de4e443bc474180a612843d7911f04060fc411681b924ba4cac17b82030d8a12841f8822d1da21d0c3a087990fc21f5c40088250f26135426b92b10a0e15bc89647af84060fc41cb85b900ae1ebc1de53cd805e01fa895c2030baa10147ea911104061b142ea8243279a0e741f8822d16ca4f3c868807502ca0f3485685d3005e442402a912aa79f12a489653cd9faa447c10185d508060fc4116824316ca1294896535983624d62895c39d040608b403f87430e821e643f088010efe4ac49e6912b0b9e0f329e6c20300ee01c488490650b764dba9e5c07124e54f262cb85b50bb94f1e3038502a78b01dc937426784ce1d0a3d7c20307c208b43d7939190521cec995d39100fd1fd63c085710f321fd2894c5cb0f2b0e749e243cb80be4caa101c7952252172c10183d1073a4f1c03583caa78f080c7ea83e9222d4f161e883ca8adf15bc192837b257314d495c40098b7a0022402c82b10094b3611a85f6903f0bec9669306901b207c40653c384ca167420f93a0a653015c08087ee9037007c07347ef860212bc99493708f2b1e5488f47a7a6564d2a3cac20307aa445a3c8c83d0f2a0cb23a9c7a70f2100262ff86af1036209441587990fde1d4c2b8800902811e9e408873e8407080c3d3807120ca01ac0778fd4a78317b42c747a78f4e080a9dec101091e00f408c53bb892213529dac36505e54dbe0d8821326dd1e9e88f87a700d2019c02791090b8e4444868839727694d462539350a6ff169c9bf53b18b7e113c1dd47a79faa444488f87a700e6442410b93a722594eb62c286488f4f3f54888911f009e434425393510f4e44229a8c39726a11e9e3d38fd4a68f12bc17e9346a6a3085c2e393bd075d1e9e0379350875f0be49b84203a2520ebc7ea92a904051d461ca856a84070ebc7ea912902d2444488f8203011643443d384a700c2445c3a8934a8f4f0bdc17c87a68ea34eec9e04203a762444403093ad011a004c0219117215a4f0c35987512212129c2e6820305ee4f029e1d3ad011a010c8569117002601841cb84a7278644242e3821126554f0e2e682030bf20bdc2c89024a75b01849d652a9873a172c1fb83ca904706e492e47a7a212127e0dc92a88937126c274849e8ad7123c01e84d50fa21f5441587e10f4e208c1d8856b0d5d4e9e03193a6a7830404247814109aa4efe3a987990fad1d4688882f90b8e01841cb84a7077a1ed44088751028204049a553bda6c20ef29ddc6bd22594ee62ba8648a76f13e427984b0a76b0be425383bd0f6e1f843bf821126e14ece1a08296a75b0e5c1038235221206c42e382f9275a07ba9d8c16921a14ebe1998296a75b1e043cc87b92757129c1de5025807a123c08083b102821d363d284b990521d321d7d111045240941d784b921a10ebe1d793910ad615a4029807f0e861e64412912d0d7a12a417e86ae8adb15b42b493a985f207ba9d3d36726c24c1a355c6530d554c1e0d89306a74b0bec89653a38f4e123c41587d109b1409607a9024a74317fc30b5385820205021d7d385075e014c02880f521a241949cc9024875f4e441d7539f8336037a1d7c07f0e7a20ac3d383af222d4e762c0858300514e6e1cb830126764dc49b0d3610f6d4e660cd930aa72f1e9c41593958e7a01fa9c9c05300fd4e460199116a68709f407043af80660e5407a9025075e0ec4209848f215a011c077934320c94e3e0d080dea71b17342fa538b80ae4d9a9c4c82b0fde15c29c3c1b9040520664148818a70b08a48885383800605029c0c1b100aa4c1e2e29306a6ff1814315537d850a18fa9bdc39500660ec29bcc6050c914dde2e48648a6ab4d5431352f78eae1d8a358c25106991ab697b87a68adf)) (q (ReplayFast.packedGroup 6 0x41ae2e38063050a110c97943ad807a0eb2834c5c700c6192c831d34303d9418614985d124f9417e14992ca9a77129c69d505da74a4352827c02901ba0afc1c48308a09316e43fc87f724be4b8c96c845d07751e9e82e806922261e9c93790628f4f444c82e87a707a2418483485bf02d2413c03084a70fae1ed4992816b2092417c9c282fd20d54186045839700d20f442e8938705ee05ac0b49049209e01842539385264a1ed43eb8569204a41823ebc0610fad5006338858e8ea31af43a853ff8ca64d4c35787d90f51432e25390caa7fb0ae417553fb85824b4a9fcc2510b1d44960878028a21315f431350cfa24a433a833d2450bb141768898169209e41743d3906720c6171c88483d1094e0ef43dc93a920be4fde10883aea0cf0f441fb906720c216ec10a935d0ff2497c3d1816b20914fd691c92e8a7e7169c2fa50c9894e43229f8c41725b10eb624783aca7df147c37753e78b2617629efc5cf24e54e8e02f8740a7371e143aa5357a7461e8a9a8c51b092d4be602d92f8a68f4e6c9b4533d8826030a996c51d086907be2cb86c503dd0486090810ea223165436085dea1ab00e49a350cd8b420ec2699c28303d91e9e9e993571a6601040b487a72226413c83184a700c205ac824902320be417417c85c7270a4cf41de47a7a7a64d5c699804102d21e9c0349113209e419c83185b9094e01841de92e30fee023482f820721571b142f14d3b894a43523d3d3d326ae05a40b58d3b209e412482f906720ba1e9c83150a3894e0f2a69dc2031a76432c9f3910e9a77428c69d8445224242ac8838219219934ee69d9111094e441a888c05905f2444410c9121215e4cb425387b5264a4e12888c2f926a2448485590cd8d8a4442851d0a321a6432436282190b7615ac866538b891e4dba9abc20322264f7c035924126ad444e0798202a217311c09d8c18a04708d4034808ca03f06e42e8938700520afc0875013a216444c10a91049a6705a4101938b203e404c830904f0832408c83184a71a6605ac824848f27d635029f6d36307794fae29093e9892e13e421b53e7888a129c69d5125894e12a4892538ba22a01ac920938aa7cb171c10883caa7c71224957c76b09c9408e827806b079a41ac82e830109520c2c65c501fa7a64abc0b48203203e111481145e38bc615a42f0501f9a76408c07684a7203d1e9e10c82f9094e1e9a9f0c7f70bb14f4e03583c8a55f080c95793d327b64f7e1ed9062a7b701ac92053d3a7b601ac9e953dd8b9217da9edd2af24824f4a9ecc54f03494f5e08087eea7a7080c1ed902381da408a957c20327a601ac95753d5881e0292767cecd1d9e140a9e9c20307924aba9e7c41925c94ec62d385f6a74b49149ae539ba5e24d729c5c3ed07c644629b8c79b07254dbe9ae8597007a1fe492f83b0a6d3016c14185bb03d94d762cb85dca6af0fb48335351a58e4d2e9b0930ca68f106496c52f3a5e64b1a99fc5950d82178a99dc387060d4ce62e485fb0bee1c4c91c52f9a65a171c14192f2a5eb172494052f38f724ea40f6510b8456084488552cb8ba2080288ac3e307b64452005c74b00154b26406863ea55f0fb41ed9120879b174c1e652418b960f32394c50d0e51042e90a810aa3d3018499f483d80aa4be2418c3e1267120ae2dd92f49053164c9d248278b764bca410c5bb268d1c962df87248fdf018c3f7481580c64d42408c21926b908160dc82048fe71b748f447f180aa4dba2b6c05f0ad91fa6031939a8fcf0e5c99d43af80c60eba3f0c1af255d0d8636983608fbf1b5c96547dd88b64b220c1c1710305064e0b98192833305cc0cc46e78da61b9a0e2c1af0389070e0d781c2839306bc0e4418582e206120c3c171030d05fe0b8817e830305c40c043ab872a0eaa1d6c39507590ece1ca83b2832f05cc0cb419582e606520f4c1b103d10ef61cb83bc83db06c40f641eb836207aa37dc6d50df51c0636a87008dfb1b5437e47db8da64902371c6d30dc51b9636986e48dff1b5437f47a387ce4f4a3b5c7a30ed51d7e3d1875e8f871fa43f347998fd21f0a3a1c7990e85102e3f0840a8e5f1f8439747d58fc21f523dbc7e10f6d1f0640a87c08e8f20543a34789904e1e223c1c8310f050cb6418832c8f7f20c43df4785907a1e123ecc81110411cae415872a8e4720a439145718fe615c23ddc7f10ae113963ef84e48f2f1f7427247858fb213923c1c7db09c9102e3dd840a865b1e5c19642478f0a091a395c783048d002e395800a8e471c8c005472f8e5e002a9a4c6e90b5a4d5a996c5c700c611141dd532b8b9e0f1a993c05d27614c360319370a6070f7c9c542f5873a0bd2969c6db2619071e2cf81c6a58f018c98152c182ee4b1a95ec39f25791bd636b86f4a5671504960526d844a4b4a92ec5cd25651cb6037872c821f05e4087465b8db6196a129c1bb04a51c1636c87048e131b64384470b8db21c2a100c1b9040110461cf8410831f05d40c741e5836e07920f1c1b703c5077e0db81de83c306dc0f0460d8dba1832379c6d70de51bc636b86f08ddf1b5c37743cd873a0f32162c1bd058912161d08484834b05dc0d246f78dae1bda3d0c3630f4148961c592c281931b64064511f80ee49b288bc5272449444688391150b7615aa884c05d00c64172868c34106760c1a856c29301c941960af81f101c5) (q (ReplayFast.packedGroup 6 0x49be2cc85b5209e00da922c05526b104fe09f904303de03d4806509ba13601fa8f0d24525c9426e39e9297006d3e4e0078410827f4bcc8ed81ef201a0fc40f7900d027e013c029805121fe4e6484d413fa5e6476c09f91350b3250e48f085b5283607bc99b900c827f50e4a0d81ef201a04fc84d805100fe478497991db0b6a506c18687ff26ba46a209fc049036e50e47c991c1073a4bcc8ed941b03de403404c8071005203fc985819124de01fc39d864b097250f42508159027e43fa937c1ef201a014c02a90ff22c20564937543d80e207bc80680e124e609f42e9943ca87f07bc07d900ca66f4cdc2ee543d887e4582a1dd43900fd50de2cb9436a87307bc7cb900c9f2707bc8068f931f2f00cc8d44f93a35207bc806805728364e5c97991db0b2e07bc8068057014e47842da941b1f263e5c03f873b25c60eec1de8449089a110ca1b539f80da4e7a979c1ef201a03ec8e880f5208646a40199431283e4704999941b25e601240239135218e16943a081ef201a00cc9998057272d4bce0f7900d01f647448d480332862507c8e0933300ae506c979807ea817169497292df0826095498b52f383de403407d91d101ea410c8d480332862507c8e0933300ae0264a0d91e11f323e5439e873b24be4a5c325935922c201bca0591350b4a4bcaa1bc3b125ca143c23b8425286b1f043cb540b8466502a9acc5c126b150c6a18909aa8671284939543183de03bc8065429859e50a2a17c5a90d8e17caa16c0750eed50ae2d292e4a83f172ca0f54298b4607229e7c5a5279d4a5632592e303da1f5c13e929521fd509e09682eea84b1034306542385720c22946d28d064550862479410a83f0fcc17a43ada526474420c83ac8f271e4c8f1541d8ba60802a0dd18303de08a4806541987a64be2a0bd2e5282b49142ee4037806e097c96f5413807a0b340e4540f80be0be43bc540d8b62078a9f6c03f07ae072494c931ea7530ae41c38308a74b139c25a53a386ca48b29adc12d24094d0e0a4810ea5b308dc0228069281549fe2d581e0a227085469992f125a1418e3629182a09f4a5c3fc85dc8f1b00fc2d28741059a1eb439881c88e83123c1d841ef82d243fc0f7904300821d0484d80590f1a4704035904f23b60fdc8119241011a458425082070506460c17c81e90efa4c949c293a4a09f1e348e0806b20c616cc945940d23061b141e891a90bc61fe492f904ea0c71e348e0806b0e82418c250911324de4582889c4a122264f4a831d0ff20c6458410a816b218e0f2c8c1511387a2444a831c78d238243fc3a0909b00b2418c1e891a9072a165c045882305ee40949d250638f1a49fc8e0478da1fe1d0484d805903de410c02084a70f1a4b648b08069204602348ed8207046216e41ee9183226a0ef4362859920c54b6602c85c725b2129c1de933387aa46a23c6c3d121fe129c84d80590f1a476c2dc83bd0f62497c8d4904f8f464e923c6d09b07f203cc8e8474183de410c02090ff00ca1d0404683d10f1a458402f904f2382129c2e383bd25b31ee49d493f72305413e1e883f72352476c10a92d88f1b01940f7904300821d0404c81b90f1a47041ce85d3104600a410083870f1f0afc184478d80ca1d0482f91e103de410c020808d07a2026487f8f991f2a0ed403084a70b7e0ef425b87b124be1e348ed940b0b9a46a489a82010b4a00fc972828d0826030c988836b04e51e36a068b868e8307bc82190ff040e1d0489a878d07a21e3c8b082352306476c3628599209e470403084a70b720ef4831d35b263d413e0dc83d101320194020839d23524ccc2da91e120c20a4c827478f87a21d0489a82070f1e47041fb91a923b616ec999478f80be081c04c8065094e171c1de87b92752418a3c6c1ef2086460c0328041040e026487f878d0d661b1436191db23c608d42d4916100be0be49a1877d264a17cc2c085830b9600a48e080ff094e05023c6c065008243fc3a09135040e02649d1878f0f1a4a7494b864b0ffa503c9f691db046a458402f9343a68607a29f6d3ed2269503e03282f705f24584811906123b647842cc85b50bb54e8e89a820727460bdca0782f923b608d48b0540fa26a081c03285d50b3208ec83091e10b6a176c3fc929727db49b49d253a386460b349d24741840e08c411b918322c2476c02f85bb0e821b1432587f725a246a20f7d0ff01d6426c9f691a9281e081c03280392746504c12f9135046208dc0f79182a827081c0b59183218e123ca089135046208dc0f7d16103de476aa08c5a525be495c1d8540f80ca029c0468045235244d413a825f27462c7c10e9182a7470f8c1f383d523a24e8c8ed53eda7da43faa06c22b23054fb61e880f923a20fd41fc816b238246a48ed90c700c2129c01c85b927da1e02a05c5cd0b5650269c3820103c6483c0f05407867609da954c06b255150163eb84a70fa71f4c3da5403807a0e54080800b27794e960b590c6a7474a4c8e0534786160be45a641ef80be0be40f75333807e16642ee87f924be4a5c97292df08260954999533d8aca11c2979d2df25ca095499e52d98b764d743fc87f724be192c3d190c702ce460c9d190fea22746a4889909b00b616ec8c186c503de15ac17c90c702ce43fa965c5bb268d444e10c9182887f16ec10d81ec887310e4275843e8ea3129c2e182fd0ea1) (ReplayFast.packedGroup 6 0x73417652ef88f212ca94ac65d05dd494603780288b0b0204121426b84d60d3416285770b0931fe331866518fd49361c286fd23d347f40cc51e58a7e10248e051e3814e183c13b51db8c7a1bfa419c83305b1474641787daa3831bfc3e58454a3530d04139518388f212528b0c5110cc61b8a89ac53f213543fe33187a0a19b48cc37150c78d521bf284dc37f20d31a7437e5065a04a10820c3c115030d418e91986fca08748e49ee50258f821d6a3ccc799106d077e2d881dea01b10442814835906a1f0421245858b0a189a7ccc1390611206e0f882968f2b1ccc228477980ea0f2239fc7470ecd178602a83df0b8e01fc97783bc806f169401b456d843a050226ac48f007a49441d843cf8b560eb602281e083df0fdc9ed418da8520b3c9464141807e50a492b9352827f011c09b8175031a140a001d18309aa000ca1c813f02820f3c2f085c9283607bc806807f0e7a4a5ca1491e523c5000e09f94310282068c8e081ef201a0f7c2f08003226a460c0f7900d027e50c40a081a3238208cc8b085c728720f3ca0d924d107a1cec13e864b25c60eb21d7c5c703d90eb61d7930d077a0eb487f414183de40348d4803307a250c40a091c10ada01bc036916121fe171ca2a87788adb46a40a091c103de403401983d1079e506ca18856d226a169484d904301321de439d941b28621cfc09f477987a20f3c926473fa0d2038414991608adb46a40a091c103de403401985e100060f441e7941b286208cc926916123061cec2e3864b25c6503c0f68779077a43fc13e83ad85ee128440d414183de403401985e107a204fc2e49431073a01c41f98f9924e6474439e873b0942497c94b864b09721cfc89a814121fe15b482183ad289115b62f08003046645840db81ef201a00cc1e7941b2862012404c80290206056486380e70e8209f42b481ec828317840019183046645840db81ef201a00cc1ca83cf283650c42b682f9204a4b940a090c7083203fc025931520851cfe0f7900d00660f449a991e30bc2000c2f885ef283650c409f85a5279e07243a083b120860b1c863848701321a4c023858d0caa48ec014854b020612d21e7c13f0bc21724a1881ef201a013c029805500ae43fc8b091c105260f3c88f45e1800650c409f81ef201a1784027805300aa015c87f916123821744149911f20ca49ca2f0d1db20c617848e091db027e173ca1880710f2a07bc806873f218e00bc926830d0ffe51127ccc1ef201a47a48664f97820a0b1239fd1db0bc2470409f85cf286201c43ca941b03de40348d480330b2e01fc39e873f061a497c94887ff26a6478c8318f99226a0ba48ed813f0b9e50c403887952836177c2dd91610526447c9ae91828bc307bc8068f970bc1418603790609037066c036881b02c517860f7900d23b60f84926830d0ffe460c8ed81ef201a0f842dc941b0d8a1782926d41b03de01fc80651e9a86201c48f490ff273250c28f4d41b03de4e4c8064f9983de06fc1218003827e50c47cc84d503de403400191350062417c8b08055283650fc8e8941f23b646a435690c723d209f421f877b01ea497c94b9043008e502a8f4d4311f3201c40f7900d01c20264866c0f520853e668e0813f286213540f7900d000644d4018905f22c20154a0d9365027e50c482f91610b8e13540f7900d00aa506c94a47938a8e1c2226ad431027e0f440d193332381068e03893d0800704fc0f7900d0006068c1e893d123820f848ed85c90b5617da0d1c1a3218e510c8f181ef201a04fca18905f22c20154a0d81ef201a46a4019939726a5068e00181a3238204fc2e7943124e612840f7900d20be458402a941b005e46a43c991db00fe123c39f929109aa1acc2d585f48f2707bc806813f2862417c8b0805528361ab601793cd0d5a1e020d1c1ef201a068c863802f027e50c482f91610b8e000c8c1944f107a09f43c9801f27551e4e09f943120be45842e381ef201a01540d190c7005e506c03f873b25c60ef4250864b261a0bdca2780030336058a305c4932199068e3c991db0b5604fc2e4800303de4034a18905f22c20154a0d804b03c6513c16e82e303461ceca1d41a3820604fca18905f22c2171c0f7900d00aa506c7cc8f950c964b8c98681ed077a0bdc13e84a102c6068c1a6860b0c911e4e09f943120be45842e3800303de403402a941b1f323e548c1944f23d2431c017807f107a1cf439d830d04fa497c32592e30ffe1e4c98683bd05ee128488891e3289a007c92681a302c551369d59430a49b003c04f924d03c547a6a0d81ef201a510c8f186c10b2a3e5c4184003827e50c482f916100e247042e381ef201a0154a0d806d21fe51348ed83e128a21dfc0f6827d01c60644a2b8003094e47a2a2bc1ef201a0f842e38055283601fca2ac73b28a74b8c3eb54518f6e1f5aa27c13f2862417c8b090ff03de403440a9182a89b04fca18905f22c201c48e0806d21fe0034a0d85ab03c60b1c8c183af05f21df494e83230d664ba282fc06f20bd4eb62bf93aca89701240f041c3859a070aa24c165218d511e32b82c4a3cb50bc8f2544583de403411685e28f2716442d887932351510e02585b105d2078aa20c599006d4af604e92bca87b1e741c942538c16094a9aec13f24e6192407284a10b0a15d491286c509aa121c349870f0d294bce2c285750d25)))) (q (q (ReplayFast.packedGroup 6 0x37440228043087a388ca578e171c221e0471787f31c7652ec7088e2309de13f424b848f17bd38ee2e483f9285e39023f9ce111c2e388c19a84ef068613f471d82f3093a1fca3c0c2210fc21dd43d587809c6f03d4a554b9b84ca2f82590c17b02ee244e14980e6920f20243d592e491cf08746f3485381be0a723f9c49305a62eb2328cdeb008a3b2206ec347067a037420ad2430539037606e88e7066a0d1c13b80af10a6241ca5784ef09ee140427e87f30056385c6e8859f043e4b7c3b6864b082a491470d44158bfe385c2cf802b043e4b7c3b888070c2e4a5c3fc876d035e004c00a83350686244c71785cd1c3e388ca5d8395082a1fb4328858f0b5238ec17682cf176110562df8e27283e1052489c5b507e21772473c335068e09dc0578853120e52bc06e8e1711ce081c11082091c5e220470d48e7a966383c1438085162d03762778501015e10f419a834704ee214c48394af02f605dc4738913038e1dc440393c301d6037472a491382f605dc764841f17360a1c06e8e4891cf244c4738ec89227081c11082091226107c79a88811dd1244e1548b9a920f52bc28084ef1c6e3b6c489843d1e7a107c59082210412241a489ce3701ea02146ff4853815e0cd41a382770a0205d427784fd008a012c21e88531e7a38dc6ff8e95083e0994509891303a62ea408a849717bd244e5908213045a241e77e8f8111031734100485389de140421e80af008a0cd41a3827710a652b4132888111cf107c5cd84f7067a1c345f3863d17b922061328deb11023ba410085cd1e6a08b45934881850a084c58b48538096011401581d3295a214c07a8dea90a709940ba841f0b3a4f0c5cd8a131752202414287ab25ca0ecc08a8e791bb208cc1f58e8c882b03bc70740af866a0d1c13b8179067a05ec20a94b1036e06fc6e7802910a602bc13293371c6e386c14c8855850a244a057c4ef0a0210f41a38175067a38cc7c594bd05323be41428907015e2152429c335068e09dca58817b02f206dc01484ef0a0210f40ba88e710a622040558e3291030cd41a3827709de14040bd8179296210f40db8029037e105419e933705322202a58c415066a0d1c13b8179067a05eca6194af29620a640dc88fb005152c6a57817b02ee52c44408f8b050e03747314881a96205ec0bb80e702f205eca5f81b9110200a2a57d4c1295e38caa61c50109de10f2a60c25f04ca3b5aa5fd4bf050e0a0c77e54bf8a0213dc27784fd1c960a1473254b382f605dc0734dcf82f205eca5f4415882a0cd41a38277296605e40bd8dcf04c2099470b81b70052490c2c3858125bb0d1c19e92dca97f07840db85790051373e19a834704ee52cc20a84ef0a0210f49218dce91d30de41c948e782f205ec47388e9005152eea5d841b082e388aa5dce2b083e3cba6e7c34702f20cf40bd8177052e52c4440802911d621fc6e788e6910305dc47788e91102373e06b8e55083e383a699cd33044208547614d339da6082477a48df868e0cf432487c9a4860a5a20ac17902f638cc20a8029036e3b5c12f8335068e09dc47c4415866a0d1c13b94b31df238cc319817b02ee0e7479c8f530072171c03184151dae097c2d2820925be1f243b644158af2078420a8f7d046e52ea3e4c64b1a664db220ac2071df20e747a980630b8e3ce401c8dcf068e05bc0ba833d07ae165ca5f87ab0f6e0ec497290d507760ef4287841508ee14e43c187c908aa032c141829710aa02bc46f54bf80c6171c0bd81770efe4da49b6c1ed26da398aa5cc5d5048152ce280817909de05ec0dc80290af210f4a598e3329723b5c0f094bd846252ee07a8dfaa97305d412f88e90156214aa59d4b3266d52de11094b5a09e1f82a59c26111f54cde2bc839d266e099447d53379c46389c70b859d03c2081c11882331ba238bc01983eb00ae16e499b54b182f205ec46f88dd005152be1308e16a95b01146e894ab82f605dc07780df1c1d1f7e29183690fbd1f4e25287d326cd52a60578184a94f04b40b654a587420e7425954a38b5a1252a50c54d02be12d2304c6dd0c12140aa4fc1bb03720a5aa4ec5350daa05c42868782a9370e7c21a54998a125172a4bc6790d12163aa4ac40507fa172c93954938a1a521a834c37f20d152462308533291f1434a43948da4b6155aa45c0b9031d522627c84f30969521e1af80a90309521629a853715b5520e1b786f2a9034af4281545f8a56517aa3fc12505e151f62d881e4a8f707cc11c41f783ee08e214fc38f25850a6e14f833b053551e623b8784a8ef07c41855475824e125aa39c1f121a20a62a38c6650cce351aa37c50b0fb551b6240810ea8d705541845469870a150c37f529582224a52941c0cb2505519e0f88298a8cb0cbc198946383e20c1aa30c5b10b5e1bda834c53520d1517e1b7926086c314541b0478b8cda1e2aa2ec4090849516e38a94598cfe1bcaa2bc5470e1951560fd931aa8a30dec9cbc53b272d513e1bd86fca89b0d7433686e2a893151c388944587161c22831c53d070a1a6c83190fea87f09241c7829ca877417c1855439839a0baaa18c67d27b5506e24c940b89f210ea9edc36d0e2a147c3794833825a12623c5c35d10661b8a3b2c78b0ec94f3e23e810ea75720bc37153978d361bf29c9c5af03c54d761b185190c1e1b92999c12505dd4c563748272a61b) (ReplayFast.packedGroup 6 0x3da717ce751efa3ce41eb83b5068e0cd40ba84f709fa05ec7a78dfb008202fc0b482731d6a12cc8278e2e9f030d1c19a817502f60304062804904e539d673a8dfb1e9f490c762c0ef1cc539d673a80af1d0301040464e75868e0cd40ba817b046e00dc1398041017d237e0bc817b037201dc01440f791be4b7a076c0f701da38cc22c8347066a39c6139850102ea13bc21a80c481ef03b471984590a0213bc0248435261d03b607680f71bf503b60768e63014e01940574e2f82f205eca644e2b801a02ba713c5430331387e77c821b1ef9386e2c9821b0bb9385e7b593591de1385628c83630dc9384609d86a91d79383e90083929ba301dca0e4d338a321b92623c17502ee06b2597c285183d25a6182821105f22cba005c00b0231245e2e7937891cb17449bc4651889e311a073c0e70ca203ac0778dd08ca3039c01b86511ba2383c038806f00da389c70d8e151c3e20561ef88148bc3129c2f0465181ce03d46ea80f501ce00dc0388def00de01b407a80e71bba129c6f185c7006e013c6f393f70efe1edc1de83d51bd5039e01b806700d201ac03280e70ca2129c0b588e501d6393c72593e51c85239670f8e1b27ca3842425c5c7079519467408e2681cf38540758e44806f039c01b808b0ca100de05780e70ca20cd41a3803704e2073c59d81d1036e3a34425861d0b1e0e7411b8231039a05d427b833d068613f40bb816902d649d445d83050966259c42f888f122e24a44b48115027639c201bc0e70ca205e40bd8037036e0114118823700520e740ba84f7067a0d0c27e817702d222ec18284b311ca217c447892912d202a409d8e14806f34cc42584130ca2081c0758e171c4600dca614e23a486392201bc03f0b4a533401b4e179a6603ac71592431caa0f9c1ea8e5f25263962699c0e71c5619447118e171a66388c103816b1c3e1e347084d3387ce0f5471792931c4d22f625a93d29097039c3288085109522ee45e83e7117522f679383dd1e6922ee1ea8f4e909705e40bd884b0af215ec014484b815e039c328834702f20cd40bd884b0052161c45d8237298d22ee0bd8179109600a42c380af0c5622ec0bd8179109600a41ce8b3b015e039c3288347066a0cf41388231117a39d47938ee91a660a6479e94b3050a3b1472a48bd868e0cf445e839d1e9e3bd41a3833d05323e04a5982851cbe3b16227890a9ceb0e741a3833d1cea0a64a5994bf120a0f5c740c0eb1cb139d659d8d33868e0cf445ed243052e4de245dc17b02f2212c0148587073a02bc0738651068e0cd47118e270c5609c411882371c3638bc70f85bb00c6490c70786c52225212e0578347066a06dc2c494c68ca3533c1a383350ca206dc0dc82711a6622ec425825f248606e470d833d293e383c14188bc909705d442581b70152385a328cec5066a0d1c07394d5008a09c4a688651008600ac0ba8e751c223a0412f939d07ce27fc3ba80ab0f5650aa73ac4fd09de010c24b80451cea532c1f3848f010e2d8a73ac33502ea0d0c59289ff022a0bac58c46518086011403d817509de13f43288e171cea125c2478b250152281a762c0e729aa0114a68822b04423b12a6ad4d101ce05e40bd802911ae08ac1ce84f709de13f40b58169092e39f42598ea51e123c3424794d3894e26aaa68d4cf1c5e490c0758e5ea99f38ac07380af068e0cd419e85a707f217dc2e485cd16760a6402294b304e252fc59b8347067a0a641578b9ea99b495c9724dcf808a373aa65d4cb1c454dde30293769c5738ac92194cd01e6383aa66c0f91c5551061a3833d2881532e12f8ec8a99306dc02280289c5738ac07592431cb9531e138862aa98b0b3c58c54c3a4863952a60ce0b0dd2380aa5ec2390bed52ee0dc8238a96319c432d54af87d20fbc79754ad8ace06b2a20c299296500b601680331c45039e0bd81772882039a71dc21f04523b1220ac44f252637ba073c0e71ba20d1c19e8415296638ea71bc2d11821237e32681ec81cf02bc30280e711be38dc6e880eb16423752073c0e71c5e03d46fb54ab8b921912a20c0df2881237e2e488dea48b0fa41ef8f2681cf4914073928787a24f441f8928681cf49141f8924507a237440758dd501ce4a1e1ee8dee81cf0d1c19e817b02ee039c94382f4a88303bc07a8e0ea73b0884a205245a48a38dc6f55245a48a1b146f392450d8a4e729b6c057077949169b69245273b03d470f536d9bce49162cb817902ea08ac92285df0ad61fe492f92971c6e37446ec8039006e0ec49a98ddf090e380c025933785d204da922c5b71c6e381a8e4c60525f5413e253896a92d305e40bd896912d600a274ac5b70d72177a746c17902f6162c8e44e8580ae088c03f4bd3842e01fa59dc17902f64e723f9c2fb16751fc625285e0815f02bc71980eb0f03490c73140dd82f605dc2e387f126d902be0578335068e09dc28084ef09fa037471b87811d1a0114021843d092e2f4c3f98651209e0fe41fa8f351d2a3c9a3f9c265083e2f7c3f980eb2486390a5e9c4fd09de010c24b8501087a01143c08265248a107c5ef87f317a64f4474247f382ea284c19a83430fe54916236904f81f23cba74ac59f044216e41ee8e9497a7140427783d5087a2f4a74ad04f038d3a3605780dd1c6e0cd41a382770f02490c71dc0eb1ba91fce08a82eb17511e06015850109de)) (q (ReplayFast.packedGroup 6 0x2ec314416f80a20034949816f001a00dc024804701ba03ec5904e1f8b4a504a590cf2f1d12080c3c68f109227172c006803700920fcc11c93b082df0034894805180a20fc40b747e1836e0124014405180a205be073817702de0034077930b1cbd05be05780fb027e3d8a028c0e700f602bc028839d0fc200ac019803111be05ba3f0c0e701f61f844899243122f03bc72a4913815e37ec006930e8fc303ec02880e7015e1f840068071027e388a3f0c91300a21f8405787c9868e0cf43e489168fc3244c2cb924301de392c3f080551055244e07d8051073a039c46f8049164201dc03d8347067a490c4894b21873a237c024804700ee2c846e78e1f1c4703bc72e4e1f81ba02bc0ba8431018a095407794211c91373e0778e4292270a741218dd08fc3140427b84ef09fa490c732444d82ee4c2a0b7cdcf1d910146073816f00a200ac01980fb1c3e02ba028c07b01ba02bc0ba817b00a203ec060813f017e1f8412a826f0f5a11342b747e18826269c6fd4051815e037400687e11c56104c028925f134e03ec6fd47e18092003406e825500a24a5c3f080ef1c4501469ca817b02ee015c02a80511dda244c72c4e2b82ea03126e6c5ad0c55113639887e082df039c057850109ee13bc27e80ef01f638ac0b78e651ed604fc1dec00d248505be2dc80dd015e05d40b78dfb261e0314015804904aa3b242cc94b482df16e402b80a701ba05bc0bb80332792165c3fc87f724be4b8c97283bb077a104c2268449261e50dc006930b1b9938ae06e80af02ea3d5c7a58431027e031401580491e4e095476693c925321f8270fd30f1bf710c479740c784de031a6e7c2410ca130e627b833d068613f432d86e90e11269e2cb92e491cf39249938eda8f4b49c437247818b9e192206ec0af040e037407386518092194206ec0dd1c76239c6ef46518b5e09bc0f040dd82d205ac3288741040e13dc27e878118720fdc25987a51b9e269c0348207006e087406e8e9c9b9f01a4103850109ee13bc27e8037043a037476749a782f605e403481b90052129c4e047a589ee13f425989a7042213f4277849702f205ec73c8eed0f4a3ba261cc2070e821e0481182110b4e081c10e8ec303c209bc07349a784223a823c0c7811cfa3a940bc84f709de13f40bd83f7092e3c242598f0d0f4b123c25389ab134e020c01447819d4a13dc27e808d00d612cc78684a71cfa13bc27e84971e12123c1ea8d408ca319443a0c00d008200da356c059270919463568f15040e19441088ef48d5b081c328822b042a3b92328c17902f606e40348029006e0e7409f85e187f6023209fc431261d03de145844f22162ab2076c4f7068e0cf415084fd096639147508ead1d6e3af4252828b0ca103761378dce815f03b47b380f701ba3b5c0578dfb07f23df409f82251e3104fe07b80ed1ece02bc6fd83f51ea60fe47be8f3901ba3b5c2d283d1027e497c3fc8e2f263d04fe07b80ed1ece02bc6fd83f51ea60fe47be8f3901ba3b5c2d2803f07a205e40ba83b10e82121c7488043026e0b1c78c86c527d902be0578f5300ae3ce406e8ed7007e03dc1e8813f043e01fa09fc0af1ea6387c39d40af9e72037476b803f01ee0f440768f6707e63df411380af00fe178474880dd1dae03b47b380f707e63df41138f390b4a00fc1e8834b0a0205e40ba84f709fa1cf492f92970762072424382c7026e04fc71540af8bc23a441ce804f00aa3be446f8047015d178606e8ed701da3d9c07b83f31efa089c79c83d10d5a013c028878081bb03740068049015d037679c80f707a203b47b38c391efa0fe41f98dfb1ea600cc02b87a51c66510c103823300fe3be439d85e10c960372719c0f707a230e47be80ed1ece0fcc7a983f91bf6015c7488f39091e3c647ca87d38d7a1f4a3d2cc391efa03dc0768f6707e63d4c1fc8dfb07a23ce47c793750f4a387e97193031f2930e60db8f3901ee03b47b3817909ee13bc27e817b187237ec1fa8f531c3e3e3c24a848d1c66020c0b380291d6a5294a694e3381da3d9c07b8c391bf6387c7c786bf1e720fd47a985b90b2e06dc1e88179066a0d0c0bd8e91007a1d042b587a5040e4b8c3eb8eb500ce00a42bc82ef03c5387e07b80ed1ece30e46fd83f51ea63ce42cb83d11e321b1470f8e9109aa12947ca4e1f8116510a61ccf390b2e17540db80f707a205e40ba817b006630e47a9839d11be00a470f804f0d5a3a4403f873d24be0ec49ba8487266e3e3a61cc22d0b723ce42cb8c3901d216e473180571e7200cc07b83d126ca015c0bb864b2486038c037827d03da3be261cc0571e7200cc07b83d102ea05ec0bb8e3301de398c0609243082601bc97280e31df21e9413e8c389c5f1b1478c40f781ee3ce261cc64b03d903de07b8c3900d237ec0378ec4987303dc61c8dfb006638bc77c8dfb0bc23d4a717cc391bf603dc0388ec48bc3084c2f08eb500da3b1261ccef91c5e03dc1a384f7067a13f4032806b00ce398c14b8f531d6a12cc14184a7187138be71783e91bf538be07b806b07aa3d4a07bc0af1cea3df479c85971c5e3d4c9e88f8b01ee00ac02080491bf63b5c1f582271e9e4b942098f809e9f3ce492f87f9279103de73a8f7d1c5e3d4c9e88f8b0b6a0e7479c859702f205d40bd8b3b017e237c01482f504aa3be40db8e631dae016c145803f041e) (q (ReplayFast.packedGroup 6 0x37fe1b4812d0d160bba6fdc1f1263537de29d90c69be7151ca224de78a26521a6f1c54323fe20ec0cb82fd0df91d4628b87509bbf04cc34284989bbb0aec47240918a9e0e44386814d28761cf2005c091006a002a6ecd2b70df9206e1c3881a9bab153c1c887089b9f102428784e49677139c27889178d0a20ca489c4270aad24360a683890609242e33f86f091fb0d0419881cd04e5239614c829d0132494246fc36523520bb245dc365039a46a4986482b86ae45823f0c51903091f2631286f48ea302ac0c2474198760aac678473d87224f62392c04904de0792323c0330adf165c2dc807f10621cf439d925f25c60ec4260936c833f067c1c780e28a0315044208194889b00c42cc8830887f0414a23443180aa10fa20ac59726ea1afc83343bd87ea3a020f6c5cd259905be3eb9361281d04fe0bc817b0fc104f630280dd8b9e1912063c5ad26a902be9b581ec805b19f4379402b805a031c0158df3027a03cc6ea402b827a00b406380e701ba02bc1a38175067a10c40b7813f052e0a741de8df7082a37bc1ce88df0056011c0248deb250e37646ef80c5091e0954a084415805a031c1de8df701ce0f742dc8916877b02bc09e8347067a04fc14e8605052e05bc01680c701ce10c406e85a71b9e4a4c9bf86271bbe37ac6f78255007e0f54a08848d298104fe0b7813d005a031c07380dd015e0ef422685cd1b9e1054323813e882b379c0738deb1bbe06e46ea817902f637fc14384151c1614046f783d512161e3401480471bb114066f38deb0b9a0cd4277834309fa0e7446f83f3008e50bc6ec849705d6380c2478e36889b0ef401680c7027a375407380dd1bee11346ff82870b6a14046f7839d11be011c6f58dd907ce4e2a280c3b507ba113c2008c36889b0ef447280ae877b05bc01680c7027a375406e80af1bc60a0c02d83bd1bde0ebc3bf87b7089a37dc1ee93671c0d113601680c7015e05bc09e8dd51bc6016c1de8def01ba37ac1ea872526ee37fa1decde30f9237ac6ff844d1bee0fcc1de444d8b2e0f9c41543bd873a05e40bd85a70b96244c01481b7297905be07380af001a04fa09ec0e7015e490c006813f005a031c92180711bde01b46ee806f1bc603746f983db0fd2381a076c0ed1e960f8c79340ed87aa0f6c79740c7827a00dc0bb930b027a00dc3a080af018e03b41e8930f02f605d405f8255082604fc06e844d077a05ba09ec08301db039c3a080af02ea13dc27e817b027e02fc063825501da2cec027806b00d2019403384b30f4e04f445d85c90a0104f60bd8175017e0954987841301ba0ef470b40ed815e1d04063813f01da04f4046856f073a237c11d456fa61e02bc0bd8175017e095420980c701ba22ec6fd8ed31e6a0ef62d283bc827b1d0498780af02f605d405f861d04aa04fc027806b00d2019496e850081db1d0498780af02f605d405f86230bee02040578741027e4c3c0bd8175017e188c2f9912d204605e4076802902ee05e427e84f709620cf41a1830702c604f40ba81ad0e2605dc45589c1127638444f6413d82ea13dc2778177295903b60ba84f709de05dca5680af02f605d405f930f0c4617cc35980c701ba05e419a84f7067a13bc1a184fd02ee1b1c24a82ed09620c1c09b816301da4c6413e856f126e04f47568ea91d423af475283d5274d04f609e82f906023c8209eceed1dd23b947818e7907b61d42076c4fd09ee12c498780af02f605d405f861d04aa0d1c19e829725ba03b4a5f850111fa04f44864e2b82d212d270bcf271e5e3ba497c8e549bf705d40bd80c1082602fc12a8dfb0b2e0ef4921816e9bf7490c22643bd807e0ef248bcdeb0b2e02bc21880dd02ea04fc062802b008e012412a8dd91bbe0144a088775252e124c3d587f91c06177c2d686b31c161ba401f85a528560ec4209848726a915be77882031ee63c447588f4b1ede170c967450181ba1404057817502f602fc137856e8a03140427b84ef09fa3bf479e8f6b1eae5064732456f82de1134028876d0c964d6470b80f31c95113679780f31ca905be10180f31c91014601f85a525bd00b6073802d295e02bc0b7813e805b05bc01680e7027e02ba016c02d00a203ec7a5405181ce01442268dfa80a301c46fd402d81ce02bc0b78051005a00c42b780af02de031e0ba817b04de02fa016c031006605d40bd802d1d9210c4063405182de02bc073813f00a2039c48b8dfb02ee388e037930a9b9f08cc3284917868e0cf40bb829901c637ea028c0e7015e01442d38605122e189c314843104de15bc05784310b921814324827d1b9e0a4c6fdc0fb1c45373e05784310826015c06e80fb1de237ec1d7922b285515be03d80fb0add245e05780e702de05d40bd80c10c4a02fa473c01d26090ef6972925725bd05be0068037009200ac06e816f1c5649141de8e2f00ae38ec6e7891700fe38cc39d92e311cd373e0068037008e373a71dc0ef1c9d38ce70f93350ee938be0778e589c57014471785cd001a00dc00a80af0b4e181471592fa9c5f38cc00680370026005405780510b4e38bc006944101de392a719c16f001a014406e80af03ce01549228e33288252fc71d873b0c964d640f685c71ead38ee015807e9c67003401b8013002a169c717c6050b92163c715cb210c0a30e43224647802600542d386050b1e191c61c8b218c4e) (ReplayFast.packedGroup 6 0xae473a5333a6663b12a6dc75f29b553fe2738496a9fb13ec2768496a9f70734a3f54f98a9e4852a7bc5c90e1953d690e8392a9e73c8469051c18a7e47023fdc8070ff553c60328069052d51560a89454a9df0d0416f8272a7c30d940ec93e0a9db16042c38644a9930d940ec94c8a9d702ac0c054e986c61d427edc2111fb5539e34e9186a9cb1a6c72f506d86c6482a828d06d05fa4142a71c47f0cea49baa70c169096d16162c28d20a7730d949dc4fd7a01608847eb54df8ec60662a57c385295d4f661b193d8a9bb0ae418250a1a14203bc8084f6f80ce3dbaa66c0a729994f961b1851927c9536e41c86e6a9b337a41158df8a9af4ba43864ecd8d3a397a736c7570fc139062928ecc9c1739b470580e91c8153569748706a9a71214281542b8a7a0e146fb813b285553461c19396a99f18f46c442dd85ba0d32a66c7350fc1532e2f8823ea3c70d8c8f154c9808209c2a57c249052e48f40658633295e389aa63c1fd0531530e14e82970ba253060349386a97f05ac17554bd87a2177aa59c6db0b1d52be8fe9468a8374e542c781f9060d46a61c791a8a7c302dc1384f398a4a3ce29c5c6a30d4e1fb49f04f4f85724e2c90786db29653776290941a840b153c1c8820491fb0d5c37145859e9e23f47a98125257209241b4852b031e02dc05894af0cf21a2479081cd05d609cc0de82bb0c36273c2c78ddd0b0a00a2a57c12506d252ba2c2c5c90b093d3e7a988fd25723c847a78a6d0492183c3128355243235bc05387510a2e1d6c3e08f151b1152d629f86fca9670ae490783870dba3ad2758c3651d620baaa57c52b28fe063c13786f6a95b190c95a51a98c8619048d454a988ba3622a4fd2f70ea1526697b8f56a917074c175548383a60bc2a40c6431e7923f647e8dbe840b081479e545d83e22432a26d1ff1ead51161aa8750a3b714fc8ed48fd91fa3d4aa20c3791ead50ee7848844a86f054c1e084b69bbb0ce41a08ddca85747f40cb4f999f32065aa10c4e909f210f2a0ec38d2581506609682bb259d504e0b4873ca7f305a439e81aca7db06f492648fd86ca0d5c9fc93ed024a3c840e688fd034e0bac58482b919be4dfe1bd937ea82351a49418e26a7f3370495c824906ca1b7c36c838f26ae4fb40ba8125245e431c7908f4f139e073490c947f016e16b447286410c4d4fde20f9164a7db4ae412483571e423d3c53692190c1e146405393e58dca48dc3f053d9905e1d5c28c87e10dca029c30793a2a3c720bc3ab83650a32380c3f086e50682478a9dcc125218d4e5636e824d06994e2e1b281db0d060bb27b9c5431ee54dfe416883926db378c7844801829620029b5c065011923f61b281cd11f9431e05e90c6a6d3076c34182f0a59f05149e748fd85d60bc447e865d259d4d9e0e6823aa6cb11e434b52a3814e4a8a9b0c38103314d5e0bc82bb24194d5628c83632666060a938c0db24e14cde0ec812905e14b368ad90f705f245f23ccc3610f324b32885c12f29152f268858bc8a66b03441c08ef8a66748dc3d0531980d605b2986c1d92621062e0c580bd29014c160398200a5f3148421a52dda4020662967c60f0dc14b3628a86131e314b2e1bb837915614ae61558c5ca0c315cc9dc4205a0c2081403981a4a52b0d041998347209d4a1e1a0833305d949c606c8028a4df0af432d525785da0bbc02581e0a4a3272c4e7858ea49b0aec014522b926a0c5446751a986ca483491782bd0b1d44a62908ed30929444e5e482a51859442e1578b54a18f14a40c7505d85323e5414e504fa45e4fe41a64b9d85560ac45ce504980e210027cac06f270d3e3e12282789f17239c2c7802301c13df615e834c9ee703440cc41938276064a7b7c0650e793dae20283fb00d649ca7b3cd6f017a29b27b1c64d03893d5e069854103313d4e1588c029e9f0d941558f2118ba3d2e0e68ea49e7b153c1c8870c9e7304cc0c74f358c86163a790c2b317193c660568f1588ba5172788c24d28493c361ba921e9e131cdc1c94f038f42044477ec65d09353be629e81989deb0de40cc4ef18f3a1d5c3a84eed8c825092774c36b017a48b2772c38906993b6e126860c9daf04ec29e81969da713e421a4ecd86ca04cc05e818e9d9304b424d4ec58a32521a761c2b9029a0c2275ec1cd049247da75bc1e1008a101275ac58f03fa0c1a758c34104f13ab60458ea9839a090a752c24904e50f4e1e990489d431b5495c464787ae191a20ac3f1082907b61fc81ec82df171c0b74e1b8b76386a5e9c05517a53a161ef8e849d3b16949f64e9187ca4172744c3e5259539f61f393569bbf14946ef4e798b6a4f9a73ac38b28d507de04081f69ccb11e4a3a4e6388b6526272fc543249939761b393329cb30d9498641c38076070a72ac22124dd091e0d982468e5706cc395440b8732102a708c35f1c21381e2a18e069bef0dfc6fb490b86d2242a3f0c3630fc10ef603583bc9c9f00fca1543af80c60eba725c511289939261f493748c1700f43054e45842a4da23f3c0610fcd390e22785bf050e17fc31f47258b5e1c9221fc2e1087d38ee2959482879f08dc1e743cd80ee0f3271bc6d702ea0dbc37b861f0c32140c23f858e9c5f0e148ff8543032e04e425a4e17871e190c0fa923c9c23145ca5441318262063a703c3850df9380e1b185190eae20bc0c192950f41))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac8ec915b21ee472c8dc87e907ae467a4c9c38d049207c440d82bf132648f266ac585071a09247bd8cd524ee0a5c0fa8d130c361912689c249071a0a5c0bb86d7069a3a9411982310d9a511c21f810902d933567bd8177071a092436b834d056a1614065954d247a48ec16280112622104c3e48625222e3a9495f865d0d8e06fc1208ca100f6029c045952701fa1d143ab87871ece0d6caaf82d71a260c4466a554d81b216140bb838d04921b5c1a68027245e07d49948ea50c4a186c310846f29524c442c784112b72080c02386592a9a1bae37595c2aa9b00b48eb919f217e124c64bc2d3192d3dee0bb838d0dae48bc124834d03e2206c15f923d2b82264ea769270886754b4ad58585132650f4219952d2b560924916838d1ef6551eaa692769ef71c74a9695ab049209c40e8922d071a551c23794a90c4e410430280f51ef648f2aa3c24902ee0e340db81cf24e2506c38e81d10c3a56fc2c74433aa5a56ac4c98432a87b21bc48d895113aa24d41ad837b246a0c44a1e532981b603641c68177049207440e780c10052506cadd44339396273c38e95ab071a54b41248585086609ac93b829708de52a491d9239212e47240778ea51ef708c4802426b871a05dc988846f295200440e78f7b04d63a92219d5ab071a05dca9682490bfa02ec05a843324ee0a5c91d91c903e6551c75280290d6208c4084810502d910cead5952d049202ec2fe871d071a05dc93880ff283656ec91e87ef068a04240868105265210b421995c38342140a994d5ab071a54b491e80db0e3a3a94adf871d2b8649cc36785f1046e11c4a939005217e456c8ec91b9265243daae1c54d02da12cc04581a2ab7f179c36747ef871a05dc358834d0c8a3c1c2e7819b1f4a3d843f78ec0ab7709240fa82930b1e1874a12541b8db60b0c1a64993871a09242c281f1103648f406c86331326506c13881b7039e56ea4c9c993123625444ea853f06f61bfcad7886ea837092440d80db01b20e340f8923d02ee570498885fd29da48ecadf941aab83073c0208238ab7f160c2c48644a83700a415f941a804f162c01382c4ab7b007c00880c0ab770574a3b46fd86fe14fc37e869d1b7956e632b94472a8e004498855819d4a1bc493081d10cae5602adbc3512b451b9e307865d0dcd56d633e9116aafb482c3d081112af956ceaaf92371c9556be1b195aeab63073c04282428cc319849c455af907e2114784c7651e1156b60db81b9047556ae95c8d20805b148c01644558812117422a55a9a99e370216cc11505b1569e0e780bb04e9533ea678c5cab4b010406055a386f6568618e8392ab3f1e6c41d9396ab3b0c4418b8ca299c30c74670559b9b8237dc6d85599811605b2acbc3df0b8e20f2acac3d108e11bbe29386eeab230c4466f4701ab221c02ac9c67d0d95564631982a0ab1f053439e558d8a2e3c52377c61f0cf61bbaac5c38b0e19500629386f50de6186430f9400ab13172c2c755878cfa1bbaac2c70f1ba9560e00680e0aa030e24a8055818a461a4aabfc1392af755ec40d557d8cba481212dc25b05ad55ee1a08dfa8ecb0d8c3b2428f857e37ea04fc28f013d43460f890d128ee066c40d55738b5e55caabcc1fb052d55de2d581e2aaeb47fc7135573808a078aa08d2f71c4d3e668ff883b1f320d04a08557182aa0c2c6e884b6aadf16ac13a556d8cba1b2aab5c6810ce63cd2ab4c1bf04e9559e022816caacb16a434a55638b9a3e52ab0c2d30f41557e1ad8513022a060a3c5c519022a1e2aaaec7572ab71e74aacc375072548d61b185190eae20bc91a5411870a5042a88d51116113b5e1be8ed6a46b1f8491a86e4848b0b2c053860f0f22091413b51858cca46123b2c757105e482c16887a0860704ec29e83030eca065a925c5a90d1d0b6692582d8aaaf1a042c754db8a320d8ca6d87e0aaab09dc13980492819554e01080130181554680995510442087c7f55551843a404a92bc67f0a4e495aaa7c049008e0baa6d9c69d0d5236caa82d5050f35553614b86052a9707d43224f358c823cd292bc36924ae1bdaaa4c2ef00960bb2aa3c297053a53b497d55458312512aa54d4a91add550e1bf8de30ea955062a18385032d54fe1b4868b0a461bdaa9ec3851bc554ee0b595369c4f0e147134135826a49d2a9cc521087a13e424e5527aa4e3622a9bd51f008a0baaa9ac3d11c9d54ce10c8fe2aa63184c6b754d5a9aa54be2d585a905e154b67a98d20a1370dec29f83930eba426aa95c63301960a6aa94c47924e9549e22f8d5083bb16b4314412f825e07741785525837606e414c55238a961c32a90c3671e7204cca2551e9a8d20e142a191e89c470a747118298aa3f0bac88981e0aa3b0194985551b8b5e18a2a8cc2b90d0619d475a46b18dba1ac2a8bc28d2635545623c95138a421252a88cf7d1b1105760ae81570051543ea858073052d543615c94629efb0df47ab42ff86fe150c70382ff032d29c636d8f7c94df011c02482f0946329bc518869d14e1542e14e8297253717449c342538a424a6a04fc09f04a5542633f870f1c75442e29483672215541e2408502a9170d9c097948aa897444ca2582ea9f33150c1c291ff1f31444e17585b105dd3b9615c8ee4973b2e74889525785da16bc92b55059076381aa41c1292905540e90487a0aa0315340af81a49ceb) (ReplayFast.packedGroup 6 0x3d9c91694ce85ab370469085850fea411c01382d52b5638ec338867b06de00b4a2f8da12a5a011c30d8d6f24a2179c0fa8241011635442398d1285ab1fd46908585208e34843fa95ab004e16146508cdf06a2556415b879b0f3a20ec3c3882f2b3616146508dbf1c96368429283511ea60dac12481bf1ade145437286e30c1e19749168189240906fe1b580bd218e09c408881bf05a91fd6ad58027070e07c4a9694af1f1d06c60d887f503d5411eac88ca09f1f069c5844f7b86ae1b92778c47f0961344e23183a322c9338631e845494530efc23849d3846a1b3a3e4c38728c509166df95311805011e1b687c8804f53cc0d68d132b5654b402382450b0a43446908a290db209241c78177004e338413689d30e420db41a68f3d1ef629b466f92691de255627bdc36d222e17f432b8f3499c31c3c6df42459a261b7c390952d008e56ac2c28ca1139e29b479e90d119c2348470b95b30c820d5c4e58cdf1b42494418883752ad60e4c96983310489344e68981ac94530d441aa8a289bf7527c7ab4dc386da19c43794db3a40255624e9d22f06da274a013c9d5004e368e1b6834c9a2737540234ce183a217b411d82430526504a66ac4f9192d32c6ab0920a992f148421e42458da61e7441787570f3605c43f0920b0f4209146994c6b84e21814518c5af0c4d0b661ad82d8932706fc7c742d985b2557a4a8c01f003203823f7c0c104e11fa630782748e8b48d43ce4047808e3702375c65909020b12241c36d0c4a555488b4047808e2e32217c69d2a09011e02381ac84db09b463a959d18d509b6136959d19c109b66918313196109ae160830682af07c41c394ae827b07c41c3923c820b120c32d4047aa5a04141b683312b5604f4023826d0e3a0e34124815710360a5c66f82310fd21baa0abc1d10e3a0e342c2945d19be09ac91e923b0d1e06840cd899302d6055a135d45d19be073c135871d0b0a08c42179271028a06840ab442b8866325a0abc5850e89011ea9695ab020a0db409e8157008e09d41c6842b247a4bd411d442b8b0a56aca96810506da04f40ab833128ba337c023826b0e3a10bc0d0819b085608d43a2c6eb146236cc34e934d1b86328cad98da28dd7404407a9046886703e407d8fae88571614149952d0dd656c41219271011605ac96784712a4e18c48bd41578e3a0e34124858524ee206c91c923b19be1a3c2c292c11b66461c89c91e72b3a0b3c63a4047aa5a04f4ad5838d008e48f491c823b04721724084c08b0be5011ead5952d020a0cc41b6871d027a055c66f80cb014e0cdc2c28109085e10ac05d804708de52a485f820322fa0b34ace8c74885710ac988442f92a22744ace94e688570a4c135838d049223940a280db01b209ac0bb81a1085610bcadd8483021e49e4318865a885f17bca9391d922fa0bf487b442b88e210bc21585ef0a06120cadd415781b209ac1c681f1247a53b40f895c102ba37ea09ed5ab2a5a04141b6838d049204f40ab8745052d055ead5952d020a0db4198813d039e055c3f78cdf0e3a066c21985f108e2549c96647ef86da1d1638e82330d9d055e135838d049207c440d8dfb247a53b40ab9270827b54b4ad58105027a0e3412482752a8e54b4ad58105027a09d41b6871d071a1d1491e86050c8a179c11d47458d660a4c37585f1046a11c4a938c968dd7090c04584712a4e4d3c10190412372474c8e585bf0b324e7494c85da827b0db4198826d28ba04f2135c38d0b0616243229524827b1c741c68249027a0a5c13584338e3a1b3a135c5f1046a11c4a93909701de401209ec0a70e3a337c0658585021217c4238952722fa32841888d208213090c2c2807b011611c4a93917d01fa1d146508a6d0eca36fa082d52d2b5609241358271039e06dc916813d071a05dc38f8433020a1b5c312861b069a1bac2c28027049209c40e781b7071a05dc9388cdf08de52a4a0d81091a264b32082d52d2b560924135922d071a551c2c2952d2b5604f438f824904d609c40e781b7086650f40e8838d02ee49c407f941b0d1e1fbc084810519aa344e0e881b7046256ec23794a9192f410407a90048fdf0e341248f7b03ea1fbc91e426b82ee56ac1c6952d049209ac36b834d245e04f42c2871f0f92560430d86210e4a344c3758177071a1b5c1a6931108de52a4adc8047040642fc8cf86f323ae124c2918c969a270e340f88433247a010432285c904791fa69608db284d704f438d95ab071a54b412489cb0fd2344c75295471d4a1614a1e8177071a1c6c4e5824904d617f405d861d24e2506cadd858f247a172411d4d138b0a54b4ad5813d0e360e344e587e9287a09240e88d1324ee0a5c0fa82311ef648ec1628109034a153466f8db321413dee1c681770d6252cc1a64d13aa5a073c0e885852b5604f438d8177071a272c3f4943d04924ca4938923d01fe506c3f7868f0212041466ac71b1327264c11b816c9327090404584712a4e45f48ad90f72396475c99790be8fd30e340f8923d247210cc0e780bb277e3a92219c38d03e248f4a7682491036036c06c8993005203fc3f7413dab560e340bb952d049210cc36b834d245e335491682710c36073c4c9813d0dd749dcaa58296827b16140bb838d04921b5c1a680270c42186c312922f01b249c4208846f2952506c08681090b1e07d42f3923d027a)) (q (ReplayFast.packedGroup 6 0x114118808cac17165c1eb931eac1312342d0866e8b8712942e186aeac0f16ec2ef40af8b7602ba8d4c6d92351581606984612739516e1b4851f28b51ca63ab882f0e521e82afec3172ab14e56019859d0761072e2d281ca8edf098410f876e8adf00cc117856e82df082c0b7520d86ca48349ca8648abf757ecafe8ffcac074d3c7f1560181de3fdaaf9d5f323720f8c8c955ff89222cfaafec3e9232557ee1ea83df1fed57ce1da83db2be557e6103807ea603171c98055f7846e1942483c41f0072241c9e15175a2ea0f548b555f5a2da0f548b255f3a33e0f548dc52ffa5fe0722af8c2cf233550eea1d944ea8c714d4a31944eabdf132468a41c183823282af6c51b092957ae8a983d5229957a627c84eb0929579e27885669d03119c2328d349bb3574c74043b38a6a37620e5c1cb07654d7e0348200a24f14749af8566a23b449c1ea911ca947146c90253c7a946189c36e93c6a5ef41b497b8196abcb14d41ab85570fca20bc371865d0d99578e47e86b70725578633f95c0abbf0e3c38355dd8b960f1aaedc5e507f5509630c9424ab430e149cb54eb86a25682a3ac35b0305476e28b94ea8c8f1494a3a444d80ae191a113c22708993a160188e849d13085474446f186da1bc20c9c37d03253bb61288eec85870e0c8ed410585860412a92c3470056183c19a82769c6f14ac71b48e5aa4a23929ffc6b527fd4d1e09c93468f4b142c3d2513b86aa44eaa0dc179283557661bd837706ea308aaebc155096d2b1e5638df715b536766ce8d4f097a351a6cec4c309923672a7ad34312d612f44b35343898613244d5513ba9ea06127f2c11d26853f6e7ed913b04263f927edc2291fb52c1e29a85370a622c1a8fdd23706c1380e70187e1068247ea973c37925cd4d8606893608bf352ec2fc4fad81de03ac0798facabab1f942ab4fa781f603e47d355d3802e003405f54e7a9ce155aae8c5d30b1d316e62a84bd18b5573e07c80f301f63e9aae6c5370eaa1d5c8ff95cb8fca57260cc80f30aad571e284850716e157168348cc2ab8713e42758498ab830da437b4ba39746570429a9463a8c6210a6eccdd90aad57065d195bf8a6a513a5d1c2ab05622e8aaddc339065e0bb2adcc01f0022030a969c2bd25a556460db9590a61b0d94139930d04ed56c629586f6ab570dec7504b798a1614245bc4f3986ce3ce2090c47d02413b960bb8ee4a9b309bca3f48c3a9b208a41168f16917f230c15588beab3b0e84258559b86aa0612ac8c1bb04e54ca6284850719f529fe99482b314fd18be2d7862e94df29bc98b534389024d0aac3c85f099e21daa6ec15529b940ee130825f20754a9e23392a695072a0c8348a8aab0716a42d582ecab03142c2838d189a3f1a743548d1eaac329240558d02960b1434284850714a52be658284c509962be2582cafd097a2c12a77c36529dd36ee284850712fd367e6dd84c50996367a6ddcdbb097a36b2aabc369292e1bdaaa6c5270869534e15d8345057a534a418c6c1106152ee0db94baaa9714dc39c8194809b074c02648dd85620aac46e4ced99da133c68f4121857604821d6c5af07594d0e15d934294b3142c286850914b1551e6138751143954c623f84b4aa5b142c286850714c94fde9fb9178aa4f0e2c135551182520132a79c06b008a0232a73c761032d4b761bc92dca99f01149b554b3833605b294cc1db0b52237a688d2991a3e132c68854af8b5e0bc2a54c14f0965527e036806f29b929fe1588a7e9663142c2848aea962f2c5c5984d018a161424680524da45e49341a654638f86155a598cb3105520a9458e4b3197320abc598543d8afe15cc346542780da01940b64aa79626132c57f4a81954e0aac1598a80954f2a9c1548a84a82720ac1ab921ea73b14dc1bc932f8aae1d840cc5329950a0abc54952cfa59e345c2648cf2a59f133c2658ceaa54f11945af4d698a1614242838d68a533131425e8d1695d32b8c2658ae8962f0ac415582b3162d482eaaf92f71dad474e00c800d026d411e33995569f33148cac34d338a461a1c37947e986c61d5c41787e11a66029c3f442d98cce0b6216ac4791c5d009e01394f2837f05440fd830a804f161416a86d92b560e3c01381752a5a0dac124834d056a474c584920b19421c24383852f0c6634847cc8d89208e0d443b1876701a61e1c39981bf08aa35ba905c2d50db20e2c01381752a5a0dacad58249069a0b0409e86411036385c8e9920b03a24942905c1f7261609c28f3c127031d427e2d8868e9ccb14947324e33806638ca3b7c07f0ede4b7a83fd07f0d86427a8f2c525092d474e0d38026a30f01b49538162804f009c10394f2a273003cac150d183c6431e007800d01bd428618d831f1a451bc6310867b0de1042611d810904713e66a888cde86070df41814ce18a7e0354670418786b6144c0c34f8f8a461252147c147051d3dce34294269ecf0dac86342d585aa53ca098c52506d602dc0984d1387063dca3fac54d26991bf61c38f9883832e340e08c0289b70adc16c42d59b82081c69082d50b0a136ca9695ab0fea32846de8cdf06a2568c3cd883b0df91fd6124804706f604f440d80cb0c6635bc6c494a923c91bf637e8d8889b7348416a80272a5a0dac1bd817d0b0a32846df8dbd06a2568c332879b0f3a20ec41787db0dc2136c28a860f0dfe) (q (ReplayFast.packedGroup 6 0xc34327896f090e3abc34a81651eb6124c74341178db61b5c35986c1213e3d6a003c1d703f20f840f480f51c5201240778e5b0e4a08cc7a885970066081c0f2931d262e0b1c0be818908263a1c97287a90f5a1d2c3a18117000e20922b7c1d703f20f840f480f51c5201240778e5b0e4a08cc7a885971e1e00cc10385b103a23d6c98b86c1082647842f141d78e4a0f840f48233040e0d1427d81b7073a01dc20e85b103a2075c499856f01ea03bc71889f11cc115be1ce80f501de2e8c3f3856e97470d1427d8e3d1cd227c698e8099031244924b7c053104924ce49980f501de38c49cc8e60926703d407788290fce38849cc8e52905338f49cc8e688fcf1b042f187f924be39222b7cf1f0ade1afc2f1472587c207e40f481b71e5601dc20e81d103ae0e741a284fb01ea03bc7128e57263a02640c48029273e043a20ec6dd0db60e74ae843e183f207a411981b10dba1b6c0db8df91be20e742e9858f0b2216bc2d881d103ae37f41038de91c0a1b042f187fd25224a743fc925f1bda0e5403b85d3182e12349a983ab000a00e4209841d1ba61c9470085b507c11c9636e84d98db219121f0c2070db218cc2ff93890ca60f8493e82f7064a2e8c26c43e186920cfc98b829c83f306c41f08ded03d206c41f0872504660ed427684fb080207e42d88e05092a12346a141f983620f840f482331bf2081c6f486c5076a10042cb87250bc61fe492f83970dba1b6c36c81b704de37f44b98d5712de4bec2c78e0103f217fc65d938b1c111ee628595e484df1b7436b951b0c4e09bc2098dd30072269a392c1e9046606c41f083dd1bf10f861ef805707c207a41198f37006657e439d92e326063e1a1f0c20707c21134785456f80661fe492f89a7082603d40778e21262e394a1f0c72507c2015c2b747258fce3d041f085b900ae081c48a87b90f6e1d0c3ff807f01ea20a40178e251e763a0c1748724922b4c0c7a147e787c216e40f48207122a3c2c88887f725c603d471280ef1cae01bc985819b1d561f9c7a14915840e11323bfc6bf1e81193e2cb83eb26f507a60d8824103d2245427a833f068a13ec0db85ab2b12193c2f385e90b920c1c3bf84b10db2241449989f1197e32e434d8fa493e31b6418b8cf71a3e3e92499c6d9197a35646a686a91f49241636b88558db21c623bfc345067e0c1c0db85ab2b1213d427d83df1eba12c4610464f836e16acac481e9122a06c436e86db0b1e193c7958033117a081c7778f5d27021dfc1868bd28c9f13d419f86d9068a13ec32783d9060e215448285f112f224a435484b112d5241636c890512661af44f8493389ea13ec354869d09622712482c345067e0c1c27a86d909f612c4499485586920cfc7828905053221547cf48ffa6964c02327cf431dd6081cb0b938083d352e448a81b1036e37e42d5864f03d237b2327cde506920cfc1a285c9060e382414c864f1c0107a6ac486dd0db6163c7048de50dba0cfc36c8345060e07a447f8c22ab131b7436d839d2b11245648a8f0aac2f1dfc3db9302922b06c412081b11bd2585c78783d91dce0d2419f81b70b5624542f485c905323c741428c3a922b3b9c36e83490db60cfc2c789050532215478e49058db253b247fc349067e1b643198285053223fc48a89050d3a17c44f056178dba1b6c0db839d29723c5c2d59588a97306c4a5c540f883e4b929d3c6dd26831b6406e4c238c8a3802412c3eb1049176e2c985da98430d2419f82990db23bbc7ac82fb050a308460d869b184524f67a483d91c1924ce4a189330d3624f299fc6a91e463c1417c8ebe917b07a46f683df1e5507a61ea83e91be106c60f481b103d605a40d883d109ea13ec45e50ab87ce0fb47994c1d9e4a1aec7d24b2f8d721b14791464f85f62cba0f5c3dd07ce3caa0f4c169046e08c477b8f171d66081c0f48f510b8e05ac8518e8e83d308dc1188ef703620f44103816903d20a141418f83034639820f4cef71e2e3acc1e881e903463e0c2e0816b1d1e0f2c2548f8683d33bdc78b8eb305f20d1419f830506920a5c0f581e909ea13ec7c48565183a12d42618c1a83d71b7436c864e83d33d947308f83088e30620d8c237046207ac10381b10c963c5c77b81e91c8b05a475941e98dba1b6402f940f05f24d642d981e928663e0a0f5c1b10c96081c0b490ab0b76391499f8ea71c8e019475f84f509f60bec9d384b503d63abc14293df1d714cfea0793411e4542ae0b482311d463b9c1a2833f060a13d427d8f05096a12a417e808b1971193e2e7864e83631fdc1188237040e42ac78b8ef703623d449d38237040e1fdc8558f86982f166c2468417075506c611b8f87046e08c479b8395073a3bdc78b82070dba1b6c19f86d9068a06dc2e282fb060e305c2c785910b5e16c47bf8f850d6e194c0d88f83267e50ce13e864ea67f3bdc17d85c500d6081c0f5877d0fb250cc35741b1850a17fc0d84c179dee0bec1a4833f0b9e0a647c182850116305a958c6dd0db24ac478593c901ba3c72958c39d0dba1b6c0db933f0b1e16cc2e796171e7e3d0c35d92b0ac2f165c9e485df0d763e7ab0acf8d27923cea99fc5af0b6258542dd933f1e01585641491111f21584e2dc85bb1ddd42ae8558f230d72178ab08cf511e6e0f646fc45958b2e16547a0464d8c9a0142b07c05b042a0a0c057560d80d2) (ReplayFast.packedGroup 6 0x1c1dc87b509262d8c1fd859507a50ee6003841916e2124c2ef8f848753001c27684fb0772510c24a83a88f6b001c7c886511c790ea61d483b900fe001ca218f710f6312345c0473b8072503a2cac6dd0dae28c21d4c0070772510c03f81f90dba1b5c2ca8417075216ac31383d38b56075c00386dd0db606dc7c883d30b1e17342e48efb20d63e321e9c48d11910ea620c8417000e510c0eb873b16c60e9c1d4816b0f62388471e8e311ba61b0402b83d32c151ec600394430ca23c6c7bf8f91106237f239dc07f076a0fea2cac07f03f2001c2ca8b708bbf3c7c00388c70dba1b6c19f8345036e16ac2c785cd060e3c047d082fb16911656003807f03f2231c0eb8b5f076a1b7436d84f509f606dc1fd85ab0b1e17945bb84b109822dca2b4c007082e106426ace930ca2384a1dcce7f00fe0ed40eb8007066e1b5c1a281b729fa0ee42d885ab22263a641fd8b4c87730ed436e86db09ea13ec2588e9b094a1af44668b6517120c8eaed858e80ff075c00386db0dae15a426a85b900fe16c4a2185a129fa1acc34a82c70b2a165c968856b0fee1ff473f92e3253a3a6c2dc83b5072e1b7436d84f50db213ec25287b1096223345c588cb077239ec97d8e970c6a4e2c191459580fe001ca2184d50b72075c7418f0b0b2a3aac03084a70fae1ed4992938505fa3d0a2cac07f000e510c0eb85691d0605a46f68057279a1cec971891480ff13542dc856900fe0ed40eb8595154a1dfc7a085df0fee4b8c3eb8eab12d212447418167122a37b24b4cf4109f613b424a81d7000e0cdc1a28b630802059c74189691e152a9626a8569089a16e40eb8aa5091a123c78f8e051d321b140b392d11d76514c3fb4aa589f613b424a8569000e2e0226ac56900fe0ed40eb800709ea13b427d8f3709aa12547c2848d16c61004552816709663acc2538b7e954b3c5c7c28337068a3a3c4b4c2ef05a22cfa26ac07f1e6e15a41da81d7000e510c2d094fd1d1e123c5b184d5080116862d889688ad301fc461807f03ae001c2d085b1288625a426a8aa50ad208ac73f4aa5800e075c03f85a1288616c44b48b5109a915a600381d700fe1684a2185b112d213542dc86b30b2e419c3d144d58d663cdc747848f02d23acc25394050ad213523e9c4a51cce1f4a2d0c07f03ae2a9479b8f851c8a3c5c36185a1094e13545d1c16b1d1d2a96552822b1e3d2a9627d84ed092a1afc03f86cd045613d41da84fb09623c8c78584a515492d461158f0a969b2dac5b1866d1679239e78b83b509ea0cfc1a284fb1d6612ec18484af05fa2d32410c307042e4b823d8c06310411d0e77b833f068a3c5c183821705f62d3a07bcf1b045e37f203fc74300fe03dc47384f5076a13ec2588007094a4c0c3d8925f16a22e8c7248f0a9747001c07b807f09ea0ed43a184fb0962239c2d58969094a3c7c5a8c6bd04522e22552c48d1b35239e2d586dd0db606dc2f2858f09ea0ed427d84b1094a270203fc74301ee16ac0eb80070dba1b6c0db8aa50bca163c47380152aee01fc3a98f0a80ff00cc03f47538452235a03fc2c70d66015c5a8938705ee3c8c11483230ea601fa5a8cf050426235a552cf4309f613b42d58969092a03dc0038fa1091a17d42e68b8104263c124f8c217270125a600386db0dae510ca7e868c92673e74a218e96903b3a4ca218f908fcf3d249ba8fa28e87001c2d593dd03ae0d2419f925d05322da41548c3a889f34f431e8d5681ef001c07b804507f2533c04680670e8503de2d580f7061e001c32886dd0db237b46e9844f08d252ac01c85ab03ae001c36e83490db60cfc0db8e010b7e03ac6eb87e70bea3e2c82e82f71c1a1b1c7048e05094a4ffa3f3c6d70db2179438b8e0c889f16ac0eb800706920cfc9ee925d1c02379414c8285166608446f440f781ee113c6fe40f78b560ed4003834909ea0cfc27d804507f24f74a67808d00ce583407b474389ea0ed400385ab27ba0d2419f84fb24ba03de15080f6889f0ed427a84ed09f637b42ce844f1c0a1d0c24a84b11c12123435a84a51b351d0e7048e051bda16ac1da81d70dba1b6c27a84ed09f606dc24a84b1091a12946a089ab0e4b17942c7444f9bda16ac0eb80070db61b5ca218ddb29fa1a343598e09094a1352187c6dd0dae189a0fcc00709fe13b421b86510869075e0fc81d7117907e619f81f900ca13d403381a500d2075c1a48345089e396c7778eaf052e0a0c1878f5d060230640698aa4889f0f740fc833f00ca13d4033806903ae001c1a484fb052e1c943a185c901ef12ec19f8345061e13d40d280f71d463ae47538e470506113c1088b3481ef03dc7268e530fce39aa07bc0f71dce3c1477f84af05fa0a1c60d40f781ee3c747cf87e7842212bc9a34743867e0d2414b8e611dee0a0c7598ef7067e0d144b48f168e4b07e400e86dd0db606dc2c785ab07aa3cda0fcc007008a0f4404641e983d20f8c1ea8f4c83d33cac1ed8f3283af0f440eb81e903f1075e0eb81b107e23cda327c6af0bfe4b2440e456f8d763c2a1f0c2fb16a107e66f681d787ce075a0f4c00729e5075e00381b107d237e41e894f2836306dc2d59588800f07a400383d1269e001c0fc81e9046606c46f883f11ea1045e0b28e86800f075c0fc81e907c208cc7a88f0f0e4a06c410386db0dae15bc0038ea9022e178c3fc87ff24be)))) (q (q (ReplayFast.packedGroup 6 0x1c787822f08022da2027c39d00f6175400281d70dba1b6c0db88c3022e16cc2c785b10516497c137804f0bc50a2e2ea807b1186075c3fc85e304df1afc3628f1e822f175403d88c30072164c0eb94150baa01ec46180390b26075c2ee804f8ffe0c340eb80390b261cec0198e490f4609bc4b78bd301de209408b804f10523aea08bc007036e16c4a21811684df001c7858f1f0f46510c73f41eda4be1afc3fc8e7883bf011431981d7000e0d2427a833f2c1a4dac0468eef1cb60a84033828b186e06940698aa88207001c0ef407f800a001c03f81df000a01fc1ce85b5007218cc2c981d7000e0d2419f81b703da37b411685dd0fee1ff43ff864b09724a44186826f1dd637442e9882300ee107417b92730b6212847a0877f27763a0c07a934500963894755810311c909be142843083db07b40eb85d511864f243fc925f000a16d401c800709da13ec9ca936f1bb6510c24a8b8083db075c2ea88c327921fe492f800703da1e8c2468ddb288638120f6c1d7000a4f243fc925f0066269c03f87ff061a104c0f6856508dd07b601981d7000e06dc3f38f250b62510c3d18bd3022f107473d407f80c2075c795807f27921fe43ff925f061a07b46f881d712de3abc1378f5b0c16045a137c00704dd07b60308f2b03ae001c0f6826f8f46510c74341ed9e563d6c30580f782d63a1a03fc06103d900e6030807f1e563d5407b8f51007207b61158f0e8073001c3288e29007203dc7a881ed1eb2075c9e487f924be269c209859483db001c0f68df10ca238a401c80f71ea2165c0eb86d70db2165420989a724be1fe40758e5b20be3bbca6782152c0e11a435987171ec107b6003865101ea38a207bc0070ca238a42d780f701ea37c207bc1d7000e0fe40f68eef16d20844787407f800e06c403f8f7f0ca238c407a81df1bf101fe36e86d901ba06dc03f826f083a16bc9a783f501ed09be0038215045a37940efc3f529e501fe03f81d7000e0d2419f81b71e763cfc2d7841d1e863bac14c856f050a209c599805507ea37b203fc1d7036e01fcb0a85af083a4ac203fc7f924be075c003807f1f1a194471c80390f464d4c499407f8ff2497c2cb81d7000e16d45b483f500fe16bc2ca826f082600cc972407f800e37f43d184151039001636e86d703f20ee479980611e9a06c47b28597072a075c00381df1ee21afc78980051eda17fc2da8e790fee08ac46887ed0ca63dd2002c07f036e1b6c36e80611e9a0e742e7858f03b606c47b28f130456077c7b886bf03ae001c2f187f9000a16dc7ba40059ee23ccc92f8f650b2e0e5427686d709f612549a9848d000a0eac5c18b3f0c2219820efc0611e9a06c47b2839d1e66001c36e86db036e16c4a21841d0b1e3a2c2d98f751de63c4c10c86bb0ad501fe79980611e9a06c47b2859703f2075c0038337068a06dc1878e2d06463da439d925f0ff201fc7b885b12886077c20e95371de6386c6fa407f8cba01fa191c6dd0dae18ba187c0611e9a06c47b28007009207842d886511ed207e403fc3a91ee23ccc27686d709f612542468b71164a184c5c1406180c201fc191830f1eca0ea61158f12861f01fc0fc85ab061e16ac030832300fe1b7436d81b70752163c2e68ef304223c4a1d4c007002a49fc030807f07520c8c0fc8349066e09dc7898007003a0d2419f8229042237d4779849d053a22021d4c6dd0b921362030c6dd0db20ea4a5583a900c21ecc20b841900fe07e42ca8f7f0bc21c923d9c07f03f20ed40eb83fb1a691c9636e8349067e1b6432280e50ba20a5a2f0c32300fe0ed4003905f0e4a01243d9822d0bc237923d9c2150645178603285e08e4b085470e45df9cc20854726449d80ca11160229311034e4c2a1d4c3a9076a01fc03081f903ae1b7436d84f50db213ec0db85951f1a105c2228f830b5626246ba8d350b1e17947cf8d710d3612c46b6444587520c8c1158f1c875301fc0fc8061076a0ea422181d707f634f21d4c4430dba1b6c0db85ab093a16ac22186dd0dae173431383d306920cfc14c83a887a7105c6ae43a99df60a14625406180fe07e436e86d707a63cdc2d583a900fe3ccc3928f3f08861c9479f85bf00fe11141e98f371e6607e40eb80071aba177c20d88131c4a1edc04c92c707763bac02780610b9a3e54755814d01bd1c96222800720be3bac19182111e15177e1e98f370b5606dc2ef85b30b92173479f8eeb0bfe4df22efc6dd0db612764cd858e888b0f4c79b807f1e66075c72b84450bbe12743d945df80ba1b7436c83bb264e16cc3228f3e893b1b7436c880d1c8652ac79f43d396a20c8e19183d28753189c79d4323864601fc0eb8007036e16ac24e83a91e85127679986dd0db623142c785c91e7e110c5b043a98b56001c36e86db036e0ea400381d7064616ac36c86b3172a4e3434e869b11fe3baa1d4c8d70e4a2e42191c07f03f2001c19185df07a616ac1d4811100fe075c003849d29fa1b6c36b868d0d2a1acc1638f751e26123c3e9449d822213b427d849d1ee2124c5c045df882e2dd21e9c07f076a075c00383fb16d10c8e03f81f90dba1b5c19183b994623da2191c3a9022201fc1da81d7000e1b7436d81b729fa0ee42d885a1091e2d8c464832287730ea408894fd00fe0ed40eb8007077217541fd848f16c50ee61d4811129fa01fc0fc83b503ae) (q (ReplayFast.packedGroup 6 0x8c2cf82610bfe071c30b9033082603020ebc1d7073a164a2b4c1df07a2007400a808d0ad116862fb91ae8ad313540ef839d0ad2164e2b78fef07b63fc22b7c3e307aa3fe22b4c4d503be075e1f481d687570eac83644d9a3f6384226ad59503bd122e2d194e887c306cc0da832c83f3122c3c241df87c207e40ef430f81a6389a0efc9b3061e077c26c43a9873a56720efc1df0a3213542b7856907c21f943ab882f075241b43f087a11c2a0444053865d0c1e54e44d9456f87c215bc3f28757105e1f8420f8e148adf077c28c84d58aae14bc26a456983be14642b485570a5e15ba2b4c3e10fca0ea42b4456f873a0e842ab8531096226021f0c1df03da14642c9856f07c21f942d084d88b4702ac832456f8ade26ca2d0c4d50aad16561ce85f1011610022b7c59303be14642b784d50aae1f943ab882f20da12443d0459383be1464297856f0aae1f943ab882f20da1e84248852f03be14642b785570fca0f844d9456f83be07b426c44d5873a0e8426a456987c225fa26ac5370a6214cc44b94a9132107b626a85650ac207b226ad19f1e663cbc21841df83be25ca20ac37b07250a2e04585f483bf116420a84d50516147424e95b303be26b226ac4d5131113662c385810af2162c92844d588ba266a24ec585123510c62ae85632429105622c8431082a077c249c9c108b712f44d94445935613144db443188b20e741fe84150516139c0b494a4882b266c22d898887c31d5c4178f0320d90f4e2a694a88773118444b43aba46e38521d4c757105e41b424987a0861f0e8428d830f092e0c8e32e811126a90c3e1d095ec85431b642a3921485170e7ca4d843704df183c10ac0a727c907e6246848f26a907b67a28f490ab648520efc39f0742148424a92f9086e197430780a729b5075e1ce83ef07be46220d8c59f0edd06362b9857d0c55050e2d1803f25fe582208bc47929fe4bba03fc59f00fd040e360818c81ff08748bb40dd9b7a2e342eb8d50815f00fc1d8407f84c2087496f40618fae3a9a01cc3bf0961001e1b1921f1c29001610a822b1dcd000600080fb00090006002845903f201841a48337036e00042d581b11e5637c41e780dd1eaa09dc20b80071eb2357424e80ae800f1b7436d85c91312163a000c061000237c400280611e563d4406e8f55082e011422c81f903ae001c1a284fb036e00e4714807f1dde085474488c71cb60194081407f80c2001c0eb80051e563d4406e8f55007238a422c81f900d201fc7ac844507a602be2238e5a80ff0184003800520be03cc72d40398b2e241c07580391eb2417c72d40399dde584c0574001800a11640fc8001007201fc2ca8dfc80ff01fc06e86dd26823e3206ec00508b207e42ca40af842a3a4203fc005000e01fc79d865101f2389203fc5b5000a075c003859700fe17643fc925f21aa1e8c05787b528861352057c1d70b6a00142cb807f0bb21fe492f860b091a0eac0b5856880ff001422c81f90d66168435f85951f21013ea2184948073000400280071efe194407c8e3080030e7400281d70dba1b6c0db803900fe000479b8f830b9e163c2d88f85182e1ea43a5816902d63acc7478f1705a24ef2000c0011e7e06dc36d86dd073a173c2c785b11e82075c00384ed09f612540278eeb1e1608644088eab02ce3c2c19b83451d06444c16895fe809f0014003905f01e6395a000c1b7000210742d88005000e013c7ce905f01e639a2027c1b7000210742d884fb09da1254002841708b207e424681b7083a16c435f86cd1acd00060028417073a11640fc81d7000e1b7436d84ed09f606dc06e85cf0b1e16c4000804f1e01000610a85bb0b9e164c36e86d90bba1fe492f93f1000250cc05740dd9dfe08545ba407f80fe001201cc005007201fe6f6841708b207e400388c316e900e6002839d08b207e40eb8007068a13ec0db804500d600e42c980ff082e241c08b810300fe16c406e8e3c822f2dd43198349067e0a746e88c43050e177a07fc59300d618cc1ce8349067e0d1427d80ff02060a7472b8dd12c1e3baa081c099262200a408d8169021d03fe3078349066e09dc712841b173503760f68c1680ff011400381e104aa164c00281d700fe3d0c712856f083639e43fd93a080ff011400381e104aa16d42c9800503ae105c9d08809100a1eac3fc90d527ce1ae471f4039800a3cdc20b8f37000a11640fc84ed09f600e42d88f85009f12542468d648073075c002845903f234d43198007067e06dc20e8eb71dee48f41428c42800b0184002804f007201fc7a881031bf101fe00385ab036237c41fc93dd03be3d6201cc04f00c200e47a88061000e0cfc1a28f0f00fe03742e685e51eba3bbc18386bd042e0f8206ec0611e1e16ac00386dd0db606dc3a9858e80ff3c3c2d581d7000e1b7436d81b700fe163c11488c480ff3c3c19f83450b9a3d744108eee807306c402793a71f063cdc0198005007216741ce81d7000e0d2419f81b7120e38c4024807f1ba2174c4118077083a0a74472927305ee16c498580ff0942056c7c281911d66014c0a1874d1c9101fe78b8f831dee1704142883c809f018403f804f1e564e9c79f404f80fe0014027806103ae001c27684fb01ba3c3c362822b0bc61fe492f87a31d0e510c7ad84950f61037636e86d902060374700404f809e018403d85d503ae) (ReplayFast.packedGroup 6 0x744e794ed0752164e2c9828b873a0ff42c08579073a0a2c1fd445b86220d446d98ed687530ea400a89c113ce177422d47d38e1e011a3dbc36d24c11d360bb874c8f6b0e4496140ff844203fa3d4c7a910911ece8ff8ed68f6305d429492148f53071c459477f8a1a1424431477b800250223b7c3891d851d4e29088328e9b1b64a7c46c1824e1b0239dc39d07420f4a2cfc5510b3d1c960938f668e2f4824474462f86f618ba360c3a123c91afe1b7818e8d3f078417846618cfe0da4177462f86a2567cad146118e3e009a181c2b706261a7c18145c389361a3c2ddc3a10a46125a2cfc6d702ea14ac90a4561a43a060a26ac1cd05e1127600e89ad073a5674222449388aa499c3aa4449827212da00ac01512b1077e230899a802b0054491849303be16541ab81c70892213418d9559072623a442c837b1092024443d41df803a03b41d0896d038e077c42f864729e9124e1ab8015089212740ef83a10c8e124a24ec01d01da25b448d8595119e0c6caac839311d224d41bd88a501222762224c015003a0e843ce882f0862112448d86471c9626b2224c4310f3a20bc0ef83a10a1623f432e8697092510c60e38874802b077c0e3801d086221bc436850b002a1e7441788fd0cba12f4764886a802b10c40e380ed10be16544268357002a0c54aac443183be10c41d08ddf089253d425e859505662322224c0ed12d6165415988cc88630b1c00e849c802b071c21884490b2a21d415c801502ea0d9c09282eb2a3e000490782b3117d11260ef81c7003a03b41d0896d10be377ca7a443181da10c20efc0ed073a575c0ef84319252165415988c083bf0e74aeb81df06ae071c00e80ed074225b443785950c8e48ac4d695590f3a20bc725849c83bf142c1d48357038e1b7c00e81df077323f41cfc65d04031c7436541ed88ca155a0efc39d2bae0ea4076882d106e20e43e1873703be07b418a820112f2165446d420186ea0e8429a8de30aae2ecc1dc41eda3fe0e74aeb8859034e221c0f4c4b7027247ba0efd55907260dec4a1402392be008c4dc81df10f2069c45985072c0a268a0efc4cb13de12f44e383a913e60dec29a86d5073a575c49f80ed12ee165446c83150a0e05c41aa95590f361e7441d87570dfe47c4244848f0f0a458c22489a28047008c4f781178d0a3b22011c39d098a271c732812d022e053c0aa8879027222cc49f835523de4804afe401d804607a42c983f903be008c2c984690aca00740f682012486382a100c6d709a907b636b8015261e1352011c39f03be147c1008437004600540f68625035602fa100c1df0dae08042cf8430840303b44b981ab03be07a428f85670a8a161c2bc85610c560db43798015004603041ce83fd0c2216040b4808b0bea516ca0687a70b020e7400e82710492080445f89c1043a08242d0d13d228612bc86c4561873a0ff40ef851f0ace18442c3858105421914930832f06660db4045829d162d0a8628f85470e22159a0efc0ed13ce077c0d5887483d30e742c983fb0ac211a407685870b0215e400a80230b3e135415086d7066e0d2400086450c4e09cc06185a103d2279a2d0c0011db23dfc7c68e551c69167e00e8015261e00da2c9c0ed12e5158e4bb81c710bd157e919882a83d3262430988fa83af151425940ed83ae0f442c08579073a157c2cf81e907b603b431795f50bee17cca178207046a1acc8cd9149233a194c031859283d30f442af859f073a3c9c79581e90b3e157c0eb83d10b0215e41ce862f22c617dca178237046a463c2b185bb228d167e1e885810af20e741ea83e707c603b42cf85a081db03b4aca455f83ae0f4400e8015011a157c2e1820703ae0e7407686bf23260f9c0b4816b237a43cc85d8237046a123c88e95eb0cc20b3470f82f9099e4a3235fc207073a0f541ee91a502d205ac11a90ed2172212caf545c3873a45d22afc4c3098e12840eb83a101da170c4e8816b0bba125c4ea8525038e157a330c39d135a045c4dd462f873a18bc8c583ed231118be1ee83db2329184600e8023271d07a60f484708ac70e7488a820283af0f442b181d68c170f7c1f883e9231517862a585028bbf0f541ee8ff28bbb19f42eb41cb807e072a2ebc3a11f1d170e9a189bb097e26b22b1c56308e10ea62a583a88ac70e7445e81d70ac60f541ef8deb09a915a61f38ffa8ac7075c1ce88bd0ac637bc26a456383ae0e7445e924509ab0e7c1d084d48abf0e8426184bf10de4d4443545598a6e0df4a7341ed8a3a526a0e3c1df01da071a0f4c39f074215642af850281db07b41ce81e90ac603b42b283d51ebd07a60f6839d03d215941ea8f608ac70e741cf83a1086257cc26ac5610ab6140a0f6c39d073e0e840f684592be6158c2ae81e901da140a0e3c1df07a216041ce84d50ad257cc0eb81c70b3e0f8c1f6918b046e08d48b19115228e50bc8c785bba3220b3c17d8923127656ec950459f83ae0e74103918907ce46bc11b916d04060e748c483e7235e57cc1e885810af217cca1786b3236a46dc16786530285071e0ef81d7073a57cc10383d10b0215e41ed83d507ba465411b823522ca080c8a48063038e466496d942f0d66466c8ce86530b274c1c17d877d0fb2170a0e3c17d0dbe161c2bc93590ef64a5c0e38e15232e20dc39a862920da09540e141c7a6b21dec94b8805002a))) (q (ReplayFast.packedGroup 6 0xd1417586d700ce10f45f28ba91426125cad98bde844f173411a94c0844708741048ee68233179c9e0410f8d7a207a02bc03100020cdc1a28f1700ae088cad6823b00d2089c13282eb002a000476a8e8f007608741a48337068a13ec0b480851d66043c0808029059a38c4138825f03862e9c3b980f90e963d9408c856509922eba166c08f1d1e000476a81af0132398402c94031e6d09960b58056844f015c0008ed504ca3c5a111c05700023b5478b821d1e6e088c11382651679089e11380568447088c1ea8f508447015c0008ed51e2e089c1118265859a2e8a113c001066e0d14a5f422380023b5478b821d269e3bdc78b833f068a3e1c18387f280af088c0008ed51bf2090c78b821d1ea2584402b8f371c663a3c7c3816511cd088e19f834504464d3c18342238002090c4118ef71f0e00041218df903ce1d0a0d8c519227505be0008de104c237f2033c00102de019c76c416f84c2097c71a41438b3a00fc13094b680cf099470c4053889e30ea018c0011dc600c47c4810300ce3834029934f044e3d82029c0311f4a3e2479280011dc6019c70682231e0e08fc1d483eb1e9100c60818f2500023b8c0338e0d04463e940188fa3059e194c0a18f48806300547d280671c1a3c940008ee3044600c436e86db0b52014c2c795890b9a3d843f88f0680a73e940338e0d1e4a014c0dc8f0705f6249c1f48f4882073c9435e8fa480a7019c706849d1f1205bc0dc84451ec210740008ee31e4a00c411182f702063e8c7a483eb0b5a3e6c1e681551d82014c0d8449d82de06e42228f61083a3c940008ee300ce383411180310b523e8c7a494290eea1eac7244445802a05bc0dc80671e4a000477186dd06921b6c19b8345088a3e242e6858f0b52169cac18fa3127a3e6c13982cf04c22e9a222c0011dc6019c7068c1d044d05be19f8345060d019e792834909ea0cfc1a284fb02de0194034806b00ce39bc14b8f071ec23b04182828305f23e9425d84af183505be0b78f07269e13d427d84b11ec211140008ee31e4a08747d286bd094a35344e98b6482df00047718f2502d23b0424e8f61088a05ba24ecec103ce00047718f25043a13d427d8fa5096a12a4920823b268d11161ea8f4887530cfc1a2830725c10e86a388c7f19050e7623091f285170de41aa850d2b9a06120efc01504ee09cc04c927a838f00541c382490572483c9ab817b2a4a553c014949f2af104fe1a0833305d503b600a85af2391032600a813f006d008e00a95271e6900760929438802b00744e78015075203241ce83a1004622bc26284cb114622742a58e6509661ea40b285ba804700744e78015075203b422280230d82077a011c01d139e00541d480ed088a14dc4ac850d038e008c08891f10eae1f942ab84590b25008e00e89cf002a0ea42bc85bb0045077e00e89cf002a0ea443684c510ed03b61d0839d002a152c2584015803a273c0648959073a00540ef828b01da25d444784cb03d2259c3aa8e65093a561c2bc8563822247c224ec28b03be399409680ed0b76158a1e9c2c323fa4aca145c28b03be005400e89cf098613144ba428b803a273c0ef801512d6133c4e241df802a25644f6801d139e03241d081df0a1a141c1e98769108656fc145855113821274262864710ed0f4e00e89cf03be167c2ca850b002a1c7c1e989ec8b3f00744e785070a1a03241d0889d0c8e21222cac01d139e0e846dd86470efd0f4e713859f008e0f4c2e1428b803a00544ac89cf073a12dc09c8155051647bc3b4884310110a2e00a89ed019222bc34e888683bf00744e7895901921fec14584590aae1f8c8ff881d12b200744e789ed01921fec14584590aae1f8c41d95bf0fd61cdc8ff80150742077c8f784450952191c4e2886d0d7a10520efc01513da03240ef428b802a0a2a0efc8af0d36228a00ac01d139e03243fd85950fc6005428681de802b00744e7873b0a0e26cc00a83a10c8e175a39dc5950fc600744e780c90ff6077a2cac01d0b2a05f406481ac8b3f0c3c4d14595873a256400e89cf13da20ecadf91ff0b2a47bc09c84b7002a1cec2cf88748e7712a44e3459f873a256400e89cf23fe16548f78139096e03242cf45dd8cfe51fa2cac0c911550f4e15889588193032400e89ce8193069c2ca80c907a621dc00a85d78bba21e21e9c0c9034e0e741d084c507a621b2064c5950aa603240bb895906aa071c41888290e761b5c29185d70b76485434581110a9a24648f887350f3e568c4e44829838e20a439dc73b138d20c60e384c513ce20a62ca85dd13c116564ac81a9139e1ceca7a84450b2a0acc46684bd1191209e1aa95fc8e9b1c7c3ef44318e3e011a064c9cf086203243a683a90a461c820f4d1ff03d120862a38704903b0e7425b813923de22aa20ac35508292046284939c83bf077c2ab480d8a6a07b22e1c0d311dd162e809821d044208248a045798af2162c2e14445888a132c25e89c4901327b44f09069127520161c1863d01aa47023f3c0011d96123476f47b1a20a084c7e945878222029c0c0458186d25162218c5870b0219143d887e70862279a3f3c7b10fce0074402435f86be09940c24805835a11bc293874c8f63161c2c087b10c891fee29a853711711ec600e89cf07521b643f383a108de1ec42a5854f0c8e2be468884450a0e132cb02899e8fcf) (q (ReplayFast.packedGroup 6 0x21f43fd889f097e222c380c08b29950c1644483110636221443e81bd03720c140b494ba88231c5420887930822247c38a8013037606dc0108701008e0db43f74701837206ec40488250a860e1440e885b11c624941ad80a90fe61d548ff883b2a82389c68982fd01961c04480481d904a0d4418888e110ae02a43f9875523fe0c3c49547f3903a05fc08887f2904b25841888940901306e40de83069003037c3ba4411923e1c54197802d06e610441508801101252644a348018036008406f832f0e2a16242c181b9002606ec0db86450536237402387ee88231c54197802d0b1a009440084850a3e498419e86d70b1200842ad850308521042400c715065e00b40dc87fb103a1d548ff8800903b202418888572abe24b2404c85b2abe252a400c1b90ff60dcc40083111eae251a400cf5712551fee0aa830a8ff319f490247f38cfa126a3f8c54b26991f9e45a91ef13ad1f5e38f92608f5714dc2a185411b151ea643280d3108d136e18884da8f1b1a2c9ad477f8b964f2a3bacfad1f4e3eec07a90188ec311845f6474b815a02ac50d47478d7a1ad48c0416f853a05bc14b47438d0e542a39dc46115e51c162628a728adf182c2b786dd8bbe3fba360c057089a17241fd4687802e003406046479c1e065a2fcc51b24d613e424b45d7825a528a2eac517015644ea249c4930ea1171e29c845f076e115a2e1c355107e210c3ab8769030a03ac71345bb84a250922dcc52b0236063a2c9c5b90356337c659850b0a1233942c98cc48b7332cc0d38ac90356337cb028ccc8b3f102422e87470e6603f4228807b076a10022ccc30f0ec20e720acc48102b212d22cac53726c1164e15582b1183e2eec2c7c6251dd103b61248297245a03b413845798c1e54fa2b0c3550ac210522b6c52b28be38ec24e8dcc8ad7147c27fc67d230513b63ab882f20da484437144af810e020c01442678de6139c38440558b2e015410d882504ce581a0b3c57d057215fc2b98166893b0db46e186f124c2186c02b44918b924ec2227c0710791113630285cf00ad002e836800b0fc10d161a286d7066e00041758694888b1514768409d8c0e02742084015802a555a20ec01527d90f3600a924c877b005469943a9802a411a0aec01502b90c3600a880085a70054a0042cd802a5462132c0151e69097e00a956a847f00549384223802a46a20f7c015209d07ae00a929483bb00547a741c9802a23920b7c0152391059e00a8eb48287005471b4141802a49e208cc015292d03de00a901e815f00549844061802a1a1a02bc0150b1d00a600a80288063152c382400580ae00c400281430b322cbc0308f0b1e5608942dc931f0ff21fdc3ff929725c60c3493687d71d0a3a0c75581671bd9018659780af1e1e08842dc8599089a4c7c2b58de90fee39fc0b392e300c102be2cc86c5044a050407b8119089a3d6c0b7803f0b321b6c36b925f252e02bc02881c9090e0b1c34a85ad04c23d5208cc5990db613d436b84fb1be2381474e931f058e1fe492f9297015e393c02884870d2a16b46fe84b11c12184c2528d4e81ef089408c80f682df1fe474a8f5c81ef1e3407b4119844a1e340a086c50b321b6c36b8e9d263e0b1c3fc925f015e121c0b58e990d2a16b408c4143800213fc27a84ed09f63b2c76785b900023b1c362822b089a15ac6f0816b1ced00169a7800482333a4c74d85b70285015e0028031269e07aa002c03100ae00141f883e71bd9001601885d50002015c11f800516d1043e39b80678622556202bc03102d200042ea823b000a1b741a483370dae015c08781eb21560ef413881dd00ce2c9a087c6d916da0cfc1a28305168e13d427d84b5267e2d9202bc33f068a00c40b483050002175411d8005066e13b436b84fb05da125402b8b47169a3c7c78082f91d75015e00080310baa08ec00281eb00d6015c021808c80af00041a2833705da0b345a1403180ae043c36b86db006207bc11180010dba0d2419b826502320b4c2d3827309f613b424a80010dae0ea40b7825f079a3b7c76583e91699097e27d84ed092a1b5c78f825f16990f361e682611e763e441f4856c879b2c7c58c82cf07d23d020b7c3a9000237a46f0816f298a38121d4c001075237a410e8de085a71b6c36e811905a6160c2fb42d3802a1b6c36e81192b12163c2e682d28753000410f82291d8d0b4e1a4833f27ba0a6436b86db03de088c00086d9117a014c78e8edd1f3a15b479f4119802a52ec08c42658dae2154018425f9e160fa46f441ef802a000436e86db066e0d1417695830d8e07bc2c785cd047217ea0f7c5830bf1043e02b803100021b6c19b84f50dae0d1427d816902d60bac12f8041204612d40f7810f059a088e363924a821f13ec27a84b500020d1419b82eb04ca043c0008ec71d4e3b9c7918f0f04464f5a087c33f068a0c1400082d31d3e3abc7518ebf0446018c08742d380020b4c7828ee11eba088c2e390a285a70bf42548c6884cb000473f8e7b1cee39cc74d821d00be043a12fc001068a0cdc17586dd069213b436b84fb04e20994033825f092e0b4c2d482cd174e2eb41d18f4109223a0a166c001059a3b1c76f82d11ced0b4e36b86db00020d1419b82eb09f613b424b869517ee1f9c5d882cda5d60b3c1698e7e84cb169c314425f89da13ec27a84ff21320d2419b800104e2) (ReplayFast.packedGroup 6 0x34c55948cb96b60aa461941a5847e0692134cf3902660d9ca90826905d5085e8bf900b042e457a464c38728e5201645a84dd1009231e45988c5a4b61f9a461c515101923061cc839b0f051e961b187a4917f14849aa87a1022220dca6693e88693147c37b424d8bce07348fb834911be093433a8056917b0dec1ab850b07261af436190cd2b7d22e62ab85350a6e2c542658b00916b0e0c230863d1d4122ce284880c915f12a425290de9157012cabb48a7867248c2452cfe704223f72451c713104112be86f84a521c9004e00984ae889b004c22646c180261b0224ec013093915b6009856c82cf004c0b341c78026071a0efc01303bd008e0098022913f004cac44015802600521dec01307790ea600983a882bb004c0ae430d80260c32169c01305a50b3600982cc84cb004c132425f8026097a11fc013047d077600981dc8287004c0a141418026050208cc01302310186009806080af004c02b4029802600a244ec05f26e52266108821d1fa121262a292728027212412a8012912f109c1ce489382221262448c665226d223e285839c91174334ad04021871e0082444c38d036d221e0e88ea4910b012c24d488196aa2a142ac8b4490ff35ec3a88a7c90fb149c37b487b80d201142d8877a8e47040402c872290f31ba40634877857e51b2160c2c1061121d61b795b081ef051c07b40ff81fe080a438c54b0e1e1c261c7870890df04542b0486b8a9621aa1a2c6db0689177e1ef85de90db0f8c60b486b82aa4d322edc5b50bb5215628d88548ff3148c3fc41598a9a0562434c51b230507ae19d81ea90cb000496c484f8b2628ca425c7131be50276216809c90671874788483186c655f20c5c175031520761b39544859b0e1c16643438686534a1a4c5a7253107ae1a481ea8fdf119c5b447b18f621fba408c70f00591fbe2848b748f631ec42838b808f631434315872514111ea62308b7a8c572d5c1588b268b1319f4093849a8af7142c2838b8316f21434506812716b63d9c1588b2a85131c443c941b78dae368a060c0ab27c9004e4aa801311f1006e1c7834c8027030400989e310e206dc432891f0af6006c4e58289126d15ee1aa881c83770dec00340c1837606dc1b58271017a56442c4857b0182189a2c6c5151ef5160e28b913a837b1ec4104821f1fb106e629a948c8183030436b884906da06e4623922e837306e41c687a8837303042c485830af616343d49251018206b44538849106218ac0de81b9109220c42848984837314dc0dc85570fc647fc41d885713d11ea64aa82ab121d06f6424836d109603040d6883103761b5c0de8c47069a0e3c2c485830af6163492887a912aa261445387ef102120c61b681bb036e189405e8278904b144c08a831d0ac11fce28385568fdf1fbc45347e786b61d42060c1ab002500862a3870a8027004c01087e7109220c406047e7837606dc3f988488f5311844cb462b88ca2612183c363062a0e4a144c1b90ff606e40de828907160c1a144c83310e2143448f801b06aa18ac5838289116a1ea41c987650ec6572a3d4c8b5160e18ac2868355036e1e6c3ce879f23fe1d5c41787c30fce06648f88cb10aae04e4065811108b21ea2144c91f10e220cc31595af160e1b4c1aa8171037206ec0de81b70dfe213c3cd879d23fe1d5c417876523e21f84658885b1c2a0b2c053879104ba0c1c1858825220a0cbc09c8271051247bc547484f86aa06e41c9876506161d8c09c91ef114d20ce0dc81bd121920a632e884e82131c4c961401b8036278c084887090131fa43b14109909204244ee882906f22022414c355282621644d7865d106604b4414410993ba0c84084486586ca2192084c8d30b0615ec0dc81b7021120a60de81b72769006e43889e3003621941b2882890cb06f40db886385da0c8c175485f86220d5c78686e28e2f142c1ab831d0e2e1f6a42dc50b11f92166a818392909705dc42548579c4e54aca3448558a8a159a427c1112945213629a86fe90971b641c8922e8d7f14ac35f484990522552423c69d20f920f61f294169067247c4ee866513c520c6312836d2b210b562a282d490530ac447c4825837206f499d401b8036278c4aa81ab123e0ac415582b311a60d740dc81bd036e52ec0b488f9121e21c498d8937103b0c443f4955a901306a445347ef81a2243a3d4c7a702d918ae1bc837b1169143e15b878a884b17c436643058a36159a00dc1ab0035009623485668037247c38a81a9003622242878305112600944488047056221fa012c8470026009405594450a2e102422e875b0f8210943078f99113204dc08a901c8a1f004c01080bf008e554a00dc01b00421c540d480df123e0c143f780130a1e011c05f87a90c560ac442747a98e2a564a315c013004a04dc31580d3131623ac08a80a9203918ae80a904b01520454479450f8036008438a81a901be247c18287ef00260094060862b026e26141bc835102e62074287880910ca1ea42a08f57081239449f1904a90130de41a888091bf60ac4475481d90d237ec4c5462b8b1215ec0168f9906da18aa404c1bb036e1fce1b682708fdf06a438a885b0026006c01080df128e034c3f780470182251405590148fdf216c0098021017e238c0549014882334ec8674305923e1c540dc81b708220c14197802d11322224188831b110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150406984928f97147423488ce8e7f389c07ec73f01f91f261558c588f8f33843e582c28f2b029c64b45a388c220122c1c5a30dc50a2e14580eb01f24e72272c88f1b09138e3ed8c9e89c3138c270879113260b5a242c0110909122e1b281cd0572218a213c1cd0fd10e6e023827b222d09be1378ea487331e6c41683930d86216a17fc3850daa05cc8ff883b05fe1e421cbc2b90f910d7e28c8755105a0d7c70a43958a2e0e142c195432b35035e483839b098a0e644c780d701960e5a06bc399120e0e6c262898f072a253c1aa84e501ae143439e814d1262109c1ce439989ca122c06b4397920e0e541cb83990f290e6e1cd89de8f2b11843e34427884e57f21cdc4e501ae0e6c245c391120e0e541cb83992582032c4cc89030f8d0e6e1cd8907137e12f44d8439b87362794ac280d68737226c1cd848b130d0e6e4838895072a0d8c36989070a1a05c41cd83990f0a1e543aa87e3105a04443f085570f421b9405384590cba183c6ee489b8ada035a44ac5311235122e1ca89070a1a1194245488d8a464984439c32f2585139627289ea81af0e540be80d70359139648383950a1a0e6c1cc949d0fca13941ce894889cb241c29a83950a1a0e6c1cc949d0fca155c272875f10c303e4acd44e5872a241c286817107360e6436a853509c91e561ca817107360e6447d478186aa04ec29e86468d8311fc93742d9856e0c4c16c46058c421bda2b6c14f0fe1155635a86e288931c840134395920e21cc1ca81a7120623e21cac395034e258c4d28461116d0e5645488b113ca0e5422444478e1e00c4a2f85cf0ad90e561ca860512421c3c6ea8e3b28be22842d6867102e614dc22692ad0d821e042aa8f47235624e4460844706fa537a3c0c781125e0df4430478182e6141c3ca46c1931e12f44c646058d8222341df856d034e226c0b985370a96234c30f861900ae1e0423f86e9096a0414493456d86de1c3c01882d30c0a15b2446c88d01ae11ac1ca8e811e5a234c29b8533034e2252446c6c101ae0e5430c8781034e11c447f888d23391e069618031071e1e02446c3950e1e1ba4484919b0d6a2392360d45f0e1e24240d3889b02e614dc46986c111fe2394267888c8d83152c29586d702ea0f0449586c10879234e06b8395121a11bc4698f310aae23043f2492b881e24a405c8149291124a61b786bf0b72048c01446c18a06120405c44498892248438786c091bb179436746c1872a0e5c8c944498d8211241ca839711fe4622360c44901ae11c2224c92b0a96035c49484490e1e3bc471d945f006219ec302846f0d8111261cb8395125624a4794890d1212069c44d853706f2112446e492b8a9612040a484b2925312dc493c153017224960b286be915b06240b640b9816602e4014489b915a226a484c95b0996253246fc5a90b4e21d2458c8a9124a237c493895d034e2424458492786de20444f548df924a22a42c4895d06f6069c46f49259cca277c26289be915322a44ab85370da6142c0b988c10ec60e641cd87850fc6248e29b850b06f25722456c4cb1159248649089c3099626a2490c4c5097a26d2450c8a1097a226a454c1a7115104ce29584790d1604cc24c491f8e42375248dc533131d246633e8494922b0d5cafe491187224b02487c53308a12436283850912f924261bc88df9342118446f490781ae2732481c4611331240638e802691ff25c422f89988f2b0e6c1cb839910c2034c2a0832b0f29035e06b895689170e541cc848a91f322a447c899891f741b428c939a91f30e1443048d9a9ee17ca414c82f0eae41b441487a081af035c4b881a9115223644cc48f58c662082479c545269923be0a0849691db1a2c88b48eb8952381a46cc45f11b1239e38a804691cb22b446c899c911b223446c896491c74a2c25948e1895243da46fc8b110c2268245bc8b7134a23661bc886181a6218246ac33d051122fe0af87f481af035c0d488a890bb22fc32e91292bd2183c10a92c490a30c5ca0945a38cba1b94307912881af23642d1885110ba252406b87971205214646c88510b460a844b145a391b22174150845908d2168c06980d112121e5e1c782888b470de4430897b0f2e0e541cc94450a2e168a430c39707321504420819890bb27ac428c8d910a21c541c2899901a6255c4ef83d31eae397c48891ff0d3a1e6c49c95b7070e2484a8682b311a921464718543072e0e64428845908d225ec06988e090a3238c2a183850daa05cc46f885112f63d5c3b188c10356144c430485191be23642a186d502e60e6c1cc804710a21e5c47685132736379a428c8d911be06ac0238543070a1b540b98f570ec62304289885d0562214246fc8d911be011c28f85670a8a13cc27881ab11ca23d4158894c91cb49d4962816b2ba65252471c41311bf150c1cb839911a6237c4cc88e188a21f343b58e2691bf034c4cc4421a86a108246ec17307360e64272876b032d236e1ab88e891b327944ab81ab11b221cc1bc86d302e60e6c1cc85190f0a1e0c3aa87632b3603ac0cc48d98a82266246bd1ff0ed21e6c42188e90d7a513a012c51d0049234e4cc845d130d23461aa8dfa90cf1dac7ab47978356219a3cac7950f2d233e2a387130acd21760d5885c919b0d5c1bc95e281af150406b83970732116422887cd0ed64aca06ac8cd01aa034457948cd9896) (ReplayFast.packedGroup 6 0x1c940938d0315da322c6bd83790ff235e4a75879b289a358a4a2c5070a1625246d78d1b0556163c62b489b8866226c69544519a1e034c2048f7d08a232dc1da95d692870aac63248d791ae392a44dc89b086658146c848d7905a20dc8ff87c31245226e219880d834e2c42219ce650866141c285880d12ce069c44d89430a6a25f44a288d7191a168c60848d786a20aac62288d7061d250e28485070aa6359c6438d692b6e0aac3cd8c41107625b4ae2489b8a0e142c1b5894b15fe02f4312922d12f110ce73284328e2f22cc1ce8ae0886720344b384a1034e226c7b3816b1286166421987170556132c622471785563132219c599017a154c2c7871f0866363c38b897f899632324a1c94312fe26061558aac9287163c39d88b90fca2c3458791d11585226e1bd85531136166446687e30fca1fac8ff883b105e1cdc2ca8e271c0e51a40678009128626044b68c0f2b6e31324c0cd9329d6324a4a1c9431922019c667494386f653ac8348c669137154c4a18981073a1f8c3f5883b0e6e25fc553896d11362b14565806786a2019a44dc37b29d6226a4bfc97f12f126061bd88cd15ea2b043f5873729d525fe45a84cb1569250e4a187e50fd620bc39b8947917a251c57e4943911e2332406c1a706d6250c2928725024e04c43fc818f014e02c4472880d0a1614245758d6108c2034c39f807b02d923960a988e492bf55d44164943901a1414285850712863d9c0b2895f12fb163c6d3495f817a154c4af8625222e0394338867b1066522425b8057145210ea4afcd810b4631524a1c5090a0e3592406c6b312ce154c2508943101a02f47b3816b12f6163c38e84338b32363c219895e901b25ec4068599191d20361a8837b049216646ae8465101a4e743f187eb0566032c8ff883b0e6e2dec40d91ef1c0e0e4c17e859292f716644bbc2ab1895250e4b381a712ee250c5794979955e168c57749779566168c579494388c20e743f587371285259e732896692df142467e496786d6259c28585072652346405e8625245a34142d18c2a92cf259c4b789758b3225c24b9c18f121b02c448649719a16132c682496f9cca069c4a6496d86d605d412483870db61c7c71d945f12d71884349496792ca25ac392812726ca1fe432e894f1a0214d42cc855718e2259c686496b92ca25a42838d1492d316646844929814a24a24b3c7e506ba4eaa4b2c1a715ad2526283894892c70afc0db48cd9166357c2658d5a801323340044961816200a2327c5bd10b63dec329864e92bf14dcad58557273a1f8c3f287eb019e20bc39b80099076381c8ff91ef10b63dec46d86530b3654f4004495d8e3e38ea4adc7e5105e3dec42d82ab0c1e197454088bb1545256662085a31ab5255e124827092ab33e445a8c26929f11842328cf8929b2b442658ad89297141c2848ae2929314246b5494786ae392c3718ac50cba0acca7d8a8a928b314c2d18d7e92872b0c1bd8ea10c660d441c982b306222a2409e859292830aac55c493d85562aca49cc4790a42245a472c1490051226e8348aba888f111c25b401d86d6007244ac35b1bf520262658d988f9304fc98a82f08d4f038c3ba418d8a560632337c6f109c6239468e893916060de444a91ff0f3620246da893d0d4e29a458180470e221f244138db9113619ba404c715008e202249fc047017a18942b2843891cb1bc42718d1d1ada06ac53494450eaa47fc1558c590f2e36e41bd88e4927b06ac378493b86da00b249cc1a90de124de2658bf4926b496c459493384925552378c6f11b61243605b8028921314ac092867f2bc2536435f46f1921a242468e8a690de22ffca488d848de3138c1b6850d1b0a0e743f28757288a35b4312850d2b36029c916418d8de20632486c9330d4d06361c7836f02ea1b5ca84870f121a38eca2f86710cf6063413281ef255a10fc16295b90d7d24363878e3b0dde19c448649339a3a138c0d389090b1e2c0c6c28d6d12631424b0246f18e1e1bc46e1890d84ca577a404c2b117fd200e310861b00ad138e2718db68fdb5414413410f8fd60d4408744e389c61a9a3f4c6fd0ea91a9e4868bfe89cb14642e18e0689c72424272866f03521a9c68e8db516060de40d58a69112a14643b18809105e073427146a7835219bc13e82551a3a0d5c4de8b0306f206ac5348519125e36e40ab85c319ba381ca34937f0d461a9c7bd88fd0bfe166c30bc7ed0fd2202c401863f1bf6185a497c38f0e261e4a337c66f1a3924b61ab876511d113962728d1d1b622c0c28596051b0924ae2cd88c0924318e431a88c092371d9420a48c3a9d2496c46144e5921224345ff81a71a3a0acc6d88a69170e13941ab87e50fd648d439b833106ca517464f8cdd0eca5562486c2b11a39242662c82ab1a39241e1ad8184920716548ff87e30a6e23fe28481ec91f71a1c98548f98c1e5082472c1a91129234e0a69477012123063dd93a0916f142c2ab925906c122c63ab8e02915339b43b1422f845e54ca39cc5370e72165240bc5111ef519be1598b868ae3166c33788170ae11b6e36d92a491431d54a22489b82ae337244acd851eae2c0a431c6170f77201c3dd472386ca09da06bc0d70e45002e06b800a8013035c00447bb81ae1eea3f6c0d7271115c606b85708fd3035c3f6472f81ae1cba393c0d70e4d1f6e07c8e6c8927)) (q (ReplayFast.packedGroup 6 0x267465389a31951267648880cb1339268e3dc82b30be22d0a4d0c009145526760a78f3d133712dc31983b508ad264e5138a47148a28fca379259111d2646286828a931f2b4455e955f13ed246623c852312312636285850d148d014e004855300a606b24c3cad10b3234124b5c4b50962054c9e847f59fd203bc83b47a5995636bcaaf8a7c80a7053c3fa855300a61e944ce871f17660db4274847f0de625ac93047a588ce154c23887210c62475c4c384cf09923692029c98b0012154c238846700a61e943da899b12c357bc6748961100a30923d2d52d132226744c685350aae1f94264875713263464520898f0c1e1e92444c2491111014e4d087b508ce154c2388009029e266c0298625133f5224aa6499b82ee09241c692c1036e266c9a787fb05ea15fc0ac82c480a72c144cf805312c11ed638787b488cf11842338d3c934300240a784b70aa6267438e814f1342474c98c49a1a5161ddc2bf85730d2a1b224cfc4c9055631424cec9111e7a068c4cdc19b096d26663f39475022a33ea4cbc4650e71264e67d8d19118629024c7cd191482263c3f0499199d628ec63795b319e9263668d8c7d131a29224c7c0a708712636ad98d309317053c3fa49898aa600240d649879aa632043338d42930b0cbca03498182f2541a4bcc32f04e119ee1a8955f06225572302c36d0cf61812287c3110a1d258667b82ab187d17961b685e50d8e200c37b4497892e22b605a8028900347ac2ab401b8db2092400d470b817a189421c470986f253aa353c36b00522434091818e8cc715cc2bb8575058a4b5a00fc537265d0026004854b06d6154c0d3801f0cc6054c0a48165121a3d9c0c7846b09d205a425893d122561a9a331c009096e198c035816d001212dc331807100d6007c2a984710bd706243ba40e9a07e400c0749094803f002400f81a7286e198c0a4890d06d605940c7929f09d605a40ba840524a617ac384800f10011c260a4854b11ca02bc052819f01c61c34111957704e1198e0d3854b0db20dac0ba895d096a52244b0847f090224340c78123005202bc052819f01c61c341a682930ff63e5a2dcc4b71e7a068c39e401f8012152c3318925269a198c3858709124a0024295854b0db205d42dc80bd003e243425b806b115916e63848925034e152c1b586bf0b72048c25a9489096e11fc4bc8981015e24a24c0c3c51006015c43a85b104e925e60cf80e30e1a190c401922c924b054c0a4890d12491c2e331852b12c2054c0929319096d1c2630d92f310e9198e004854b06d6198c2928131024e063c05888e52699198e00481a70aa61c84912854b0e161c242a9846f0cc61c84071897912fb035484b470b834e152c29480bd1ece048c08d81650e12038c24b943729122522331c5530e4225344b8870b017a3d9c9dc816b0c62198c82280f5201d1c2e06984610a6e154c3908d6908de0e7484b87e3033e47fc933870b1efa18cc22a8cac92f70aac630497988ca25ca4bac16102b600a24b9c2ab1885198e3318c791a5a19b468b4663a64231ec3318c7292db575c9a787fa92cf0dec3f1936d0fd525861b581251fca25ca4aec4e92749256e311861d00ad125e24b8028845f08bc10b49598cfe445a4a4c471086d251e23084651ab925162658c6092830efc2f483fa85bb000416e48cda9120292441c5e50bd6015a0d2c38d0349215e2308d908ff30e74687465ba00a425c07490408c1318244194497815e4f52099c54d01b204cc11f445190ea188430d81e900ad010e02186be80a7014cad54433900621d20f4c47f0cb5007e00f813389024032004c433277200240f4850b0a1225240998d7a83d3069c21993b9001207a429b84971a0611942ab87e323fe499c2284497834e10cc00481e9092e581438bc2ab189d125e2198fe50d32069c00481e92c0a0acc5be41e995b6250456d8fe50d320acc546400988664ee40048505092e07a49944497824a0e9e23c849683d310cc9dc80090a12141c4ac8433277200247f286990566571a004c433024a002423c91e4801310cc9dc800912ca16640f4871723fe165461441e9886607a400489650b323f949dc81750d320e9c38bc7e3116633e21d3c1dd016f47fc41d9541027202dc25b41e9801225d44b2400988664ee41d3800912f616647f281750d3207a445982b316dd07a60ee87e323fe20ec0f480b79046215a004c009074e166421993b9119a1f8c8ff883b0b2a31348348c19057200741598b3480130e9c2cc8433277202dc466859909421f8c3f287eb23fe20ec417873723de389c70394690272033c00493a91b2641a466840b7874e166421993b9016e1f8c46640b7824a1afc0588fe5016e00a42a9895d0e2e1c7ca2f4717907647fc30d811903fe215a1d3c433034e4ee416383a712121fe438b895b156e168c57b47f99fca1a643ddc2b315111a661248698874f069c9dc89450fca1fac4178737074e1eec4a382ab156d1eee7f282490c2a1fe434cd21911364f844b0461582aa4ea21d3c1a7277225147f2812502ea1b7c36b86bf014e02c405b802912ce14d41bd89450fc620ec37f95bf0fca1efc12a8979130222d455585bd116a1f747318635156a220c1d386150d321eea4b3d20f11361fe24a2c8b315d1226e0e6808128f51fe63f1883b05662a0a219c1a70866226c2858509128a) (q (ReplayFast.packedGroup 6 0x242a981ad029e538c270871d0cfe04cc1dc80390aa60024270871d12b2253c0d6898b12c11e961b292128ecb152c310822325691cee2748ed28e47021ca88467b92321c72327c803121518365d9847f029e12dc4ac871d0d961b3c34185cb00ae039441944dd87221b640a785b91baa137439044e189c206b22f2c08702d913760a783651e7a257425b94370b9e4de490684dd2b81158e9e8868704ed04ce4ae82d681c3538c0d68c470db21ed4488852d1e7a03841328641026604a49b4450188f212c403a934c884f0aac1598b36877300242a981ad131600242a981ad0a02109c1dc850d0ac60e743f5873705561f943ab94450aa6183438f8c43008e25142f2460d884e0ee41aa850d0ac60e743f58737055600e473a897b2bfa307a213c3b90a1a158c1ce87e50eae511401c82ab0566310c59b8959084d179662a8c57117a314a2b1c9770a030e7c01c4427884e318a27fc5cb096d138648880e1a272254479e814f0b7212dca1b85cf01c202bc9bc80990e45137616f93128863445c344867900a50ee60048553035a00e40048313073f0e341248fe5029e4b0411f8129299205b2189c2ab14450b5e2f286cc8517149c00a41f983f213242678a6283f3292c2658a4e8073002401c81f905160e7c68482d70a1a0e743f187e523fe1d5c3f39475022254a456685991efa340c4358cac85af14cc23089f701a60ee44c982d708f2154c26e8509147a0c4c2a5934d096204e41da85008773034c29983b90fc647fc1878195149204e43f843b9873a223c2848a472b6a28f21cfc98b05150c4ea8a827b008d0a2e0fc803900120a2c684853308c20c4c286839d0fc61f948ff92670eae557c4c7898701a63df468d954b195e152c09c815e862714cc2308a4113ee141c06982d78b320e7400f954b14921f8c1be81390a96499c0af8a2c851707e401c85530a9a34242308533073e0a2c286835b073a1f8c3f292670eae1e1c417955f1332061468b80a72442053c68c91170c4a10c432e89110196057c65782b7062655a416b439f807207e4684853308c2154c145850d06b60e743f187e524ce1d5c417955f13320614053899d134a34641cf86e28517002401c8a4283f300e463b41b98a1a05c42998751015610248ed832903f21f7201cc009051600242a980390359014e132912a8073262c27f850d00a60e743f28757288a1fac39b80390aa60ee4aaf84e1037210c46b595b71acd06e63ab955f105e14342b181b9244236ba2b1c7572abe36ac48d8dac89c314341ce87eb0e6e019c3f287572abe053c3f192670a66153448880cb02be335a1dcc4ff0a1a014c1ce87e50eae566c05394450fd61cdc01c83b909c23294265836d193a321c4028625245a3042270cca50996327445e8c9a877313fc2868053073a1fac39b87e324ce14cc2a680391222032c6528827029e31b40afc99b2b15014e27f80390c1a014c4c5850d02be06e42658d82837314d448995b682bf14346bf8d950372557a029c98b07720db430684ff0a9a00e402984e102be562c25a84b712ba11fc1df88030dee4bcc3498649110e24ca270c56309c2132c66544e1863a0db41aa850d06ea0b6415b88270baa44ec3cd879d0f3e356c05387870f86189488b85570cba13822b1cd7f0cf6333a1dcc5530c1a13fc28680390c9e22fc39d831d077233441ba88270baa1e746b087570ac654a21dcd2210cca0ee441b885f19821cd43f3473b9b26333c1dc8375062217546af464f8c9e1cec39092248e771cec6c082d919a11ceead9866510be332a327cd7f2b66364a306c039131625fc64844ff931600e40048a61099629ca01cc00900720a2e23084ff14b61434145873a89ff118422c8a5b09fe251c312814f133d13fe3048461131613fa304c461191d00e60048553007206b21dcd515064654a201cc9a100a6002401c850d0772262c3048533073a1f8c3f287eb24ce1d5c39b89a7288a566caaf80671986029c4d246098a1a182429a88c70aae1f943ab959b2abe029c4d28d5a8c131ed46c1955f0eae1e740338cd3071254040af94a1096e52244ae847f077e1feca35860500ae200c1a090ad0c190ee628686090a660e743f187e50fd6499c3ab8737288a47c40338111077211e4a9494a1198e1d944ce841519910ee6286839d0fca1d5c8f881110fd61cdcaaf882f0fc6499c29983510aa6053c4ce83b906f60e4c0b682b30eca022c5c143b987721e92304c50d0d661284304853506f63a84463855705561f8c3f287eb10761d5c41787372b7e47c4aaf80670222193c6c095291ac1182628684ff08f252842b68d9719a60dd442f83110cba1754a8a8d6289ff363cad98d7c8073014c00489a30a0a141c01c84ff14c100e6282854d02ee54b452c84792a2a182401c83a89347002402989a114b614cc1ce87e30fd6499c39b80671346213c4d3c3892a02057ca5084b7019652244ae847f076a0efca35860508ae200c02b83410c6618324d1c39d0fd61cdc03385331346269c53e8a3706f63a8440283890c66289415994731419269e1ce87eb0e6e019c3f2882f1c960aac4d384792942213a4d3ca2f1442057ca3b82b3140d268e3f19267133926860048553035a323c4d0850d073a1f943ab94452b36029c4d18c89134b1894a108bb293472684647850d073a1f8c933853300a6) (ReplayFast.packedGroup 6 0x298a4f6c69b146904860cd812093d7168c684438387064e5c53949e9a9a23632431c59b10c514ce29a853314bd0fae29386250d81092e12593d482bb0aac0ae83eb133e131463049e7a91a51124f2c4611895278e262899e93c3118452d49df8a1a142452b4959899e132c6a4486185622fda1cfcbf909922f6a0f2c50d0a0e298a0aec3eb133e07941558c15121225640ae826709c222dcaec8c1f18ca1aa41d941e58556079460a42058eae21820f2c1e50ede069c4cf839f040a0acc59b9367098617c461d439f8aa6318c5118c650e3a307c4ee8df7073e31424eec6850d95099e1c8826693b317fc46049d7873a334a477c52111dd27561c5878f828e1e3a4e9c60f25452746008800d02c526ce7cb812706e20d3201cc9d1007226ca4e8c3e307da0fbc7f94695a75a418434a42a7854e34824dcc52313711f5e3eb8d24939326bc94542bf857e047c9e7486f8a2621ba3ebc3d31a0d1bbe96982648d9326b403046c186d257843eb45bb8e1e1bbc408867d1f320cc419792bb0c32015c38385c90d910b4e321912a85170e3c38786ef05160b4c19886c104ca16ec02b46c18e1e19c495d428b8c86577a0dac9c9036a328a029c38f0a961c3432186410516046430f86c100a5273e30f828a80970dbc2959461009527361a082bd02dd272e127830c937f10244df44ef819e17ea153cc5d054e2e32111c5cd0801076e1b6824904e648b41c786d926ae076c0e486430c82088c27780149393428418e8b8e93330e2c950942313321c324e3c11d025200a24e2c6e92459270e387867f0d951e0618b8780836b0c845a041b3836606d43c8488b8cca0d7444549c183b200a22afc37b0abe4e5a4dfc53928f11d162e6897c8dd71d1446d44ed86c613b2191c1cd24321bac191813e889f113c1e3442f885e56da4dec3110f0126ee28b959a8fdb1a743f649b986da1bdca9f9554936f53bcaaa49b586da18842d486f6936746541f48ffe93630db43108886889f113c4d7496384920e1c4b146dd8c161b724d7c5cf269e0a6a4d6c4050b960ff2179c5ab05e5002e080800a9357199418e8858917b05d41b5801a853f1c4c14f4587827223ca2b8c50b1ef515562ff8570873302a45db434b849e00a2199cbcb1e323422176c3270ea10b763c284091785099e1b2867f04cd06de12789a482bb0ae41c48177036e092c1b2815c859b0d0419982ee83bb0734375858705e1057633f954902ba508a0b3c5310a66361a0b0c1dd0696071a0adc35706f622f41cc879d107620bc2aa95be825f0e1c0ba836702ce0ae4a7193a902c21ac402b815b059a444c097802905da093c16e499d933a57f24d4cbe72922358a4d3c47f296126961c392fc934702b450849a186ae0d544fe499b9336292245ac633298d18366a3955f19050d862848360850f0d8c45a42858c1a0a1c142906e9333174498242c38586296a306d1590506424a057c0af0c191e061be878085c70fac4cc42dd85c60b72493c149124d09a61a0826890f708c443d43b986a20ee24cfc0090cdd206e124881a82cf0e1c0b342678e1e099a41ec597107921661aa88588c8f0de4323430786ea0c1a0e3c365038d26763ae9068933738445e848b78a1a142450f48358a6614dc5674361916e0d8430984df10690a961528bcc933330bc1528bca932729642ab498fa9c61a0c02b43eb855607961588b9e8097079402580490d7d010e020804280ab0fac02a498991ca01c425944fb89f617824aac02b12aa5492458c7e5105e22c24c3c5cb0961193e327914504263fb2327c2290c9d22c69ae88b092ff24340c4946c92fb237c2f9421f845a087c899472f81c6154c237894712f9033e49985f4819b033c066872e92c30a4c18549578056039c4aac60f1f01178636c85e092a314242838d66928b169cab74933877e12da48dc54b2b152466a1095128f9307343e4491388c21194642487782b621da485c4fb096908be854848f2219085e10b822f1fda086c8a248bf9c2a1b9445ac35d14552016038806d096d1f765878e1513f115b62b68ab28ecb15cc884472989fa13ea076c24912ae03b49ea81cf283600a2375c1cd250e486233dc67b1f7e03d480d467b81de03ac7d7464f84223f8a13bc2770b5e09c20fdd2d52ac905860fd8161061513ee27d86eb06991836014890d0149160628585091ae515b657985a3162113862328c4287730d741ad8a4680730fc41f38ff0801300242a981ad13160ee401c80e0826730bc2ca8ad681c3349c2658d14807303840998038873f0d8c39440e18aa6002401c80e109c218340d640e18072538c070839f0cfe160432784e909ce12c436483bf078a1dda1cfc00907720e7c3ee8d2a873f00e4004855309c1038607080390aa60e7c3c68720873f03842a9867b0ada2622099c0090aa60e7c0d640e181c204ca218c54d029e0692099c5530e3e00e438e867f0dae04cc4c4854d071a4d5c0a793370349038607081330aa61c840048039086209242a981ad188e24443b2930c81c300e4099912b29c609940ed824906ca00242a980e10c4609ca3f8cd1b099634ba394c729107d1f764a7952d0a6a25542ab87e30fca1d5c3df87dd116a28fca748d0c8fbb30a46158a1d0372309a3c6c5230f1913762308d08826704cc2a9800900721c7c0d68911188e137438f41338072)))) (q (q (ReplayFast.packedGroup 6 0x68402686852a5a19742a981350cde12f429987e30fca20ec417854d0f42216c520454d99b637dc6d74533873a34141588be889773674525933317a9119e2a9871c85eb04fca874135829e048409485e502da2ecc6ec84e909f22522026c135009a520c0fcc1f902433f94218404d826a068417a866f02ce12eca0c812d098a15d402681210dba15342ab84590a66119a36ed419061a00a404094a68a9b29f4053854c809b06842ba812d02ce19bc0068085009a029c2a6855708b2525423345758a16143453c454d8fc620ec5548a7b1bee28d225dc1a1026a0bd4216434b83a6544217ac38d0a9a053c9608fe5131610c4a1e8129010a074c2f282f5097611fc346952f048507e6764842c826b04d4764842d026a0e340a792c11fca10c4094816d0bca533c178413583f211641a59419025a04d429983cd879a1fba299d27527d613c4ae9949502d2021c0d2434b834250f4216838d029e4b047f28431025212120fcc1a103f204d4096941906950f361598a0c869719bc0b383990aa61c6c26284c31aa60e3493a84f10446069411f814b0695088e1e680870c9e208c11143998af60e642ab4135a83204d421844858bca0bd425b41f983f210b21e6c00d010e4e1c32741f98342154c38d838d029e4b047f280d901b610c44e385530bca17ec23881f9239608ac8be41a18dae0da40d082b9029a5154772931b049e07f44e38aa48343068433f83cd022e1b7433784bd098610949148cea879b15d424283cd129d12162ba81a1022e19fc36e866f097a14c458285570fc61f9441d8757090a37dc2998b848aeb068433f8369071a15d492b887d0576273406c80db047e271c178804529651b762a6814f1fca0694094956705e114ce159899b1a0512166618a2f288a32ba1ccc7eb0e6e1f943ab81eb073110b63378d11098a12f41588bf8879b119423082b117b90e6658e8b1b13fe209c5944259978a132c5e641f983f22564967850d0562518c58d869d165107aea4982b1140506862a9871f04b219bc0d081eb051b154c4a3846f23b20e649e284a5237107ae1b485270de619e42ba86f50c32015c0fa8553051a0e640f58466873347648ad917d05f61b72146c6790aea186402b847103d7022c55141a184b219bc2a9871f0342251c23780c523b210ac0b488e0834309642a9871f0fbe0da436b838d02ee149c2ba86f50de6186433c80570732116423387a903d6036406d81a1138e1214216828d069a0f3416f8722851b0d04146953b0c9d07ae1c681eb139a05bc127853302962a041fd43998aa61c7c1b485270de619e437a82590cde1f7c0bb839901b2036c0d0819b138e121421486bba1ee12a48ec448586d21b5c1a18503090a547a1ccc5530e3e0da429386f30cf215d437a861900ae09641c681eb139a05bc12783990a6701e4a25853280f305ac03c89c68a67154c38f95370cf50e662ba83690dea0e344e6816502d2512c33d42598a9a053c7f281a502520964131c08502d909662a68fe5029e0694094838d2582154c38f87df06d21b5c0bb89ed128e11bc0628b051ef23ddc82089cf069a0ad41cc853314ae155c3a589a30fc628641bf825904c61e421ccd17d23ea0e647ca85cd23b21aec8e54399a59a0e624f6c54d1fca053c0d281290aa61c7c1b485270dea1bcc30c8119139e0e34944814f096d273e1a0953702d90e6605583988dbb1b744f68a388dbb1314322cbbd2922333a03cc1ff00f1182e41184b68aeb15cc2ba89ce8bbf47b432245698dba182c2ef856882cf14d40b34121824208fa55bc4e92815087e10f8fd6956b1a0c33a8a8e955f07541324aadaa160d2c1a0954886970d2ca854aab817e10f22f4c5e90bde015a0f5d3c503d60a6a554c7e50eae1f8c41d850d290e1f845df8df718192a9e1a082bd04ca0a62552c38d02ee1ac408c82ee954707d42f48240951f099479e4a8385263cf2540d3f5093e0a6a0f5c297247648e42e781ea94fb093c9ea413588f204d2534ca77181252446c84a6385f6213a50cca190996285252bca530996295a52fca7707a6296a267c4cf17a9293e8f1883e948f2fbc2658be89477447c25848b186ca22c24acc9591b5a13246ac4a379816132c5fe4a33953a132c54b4a318a16141c6d34a2d86ce19fc43e861f0c32538c02b892709fe1b32514ca7309961e345304a2593323052508c2b91ee526665128a1105c6266451086df0aa61c744ee8c50933305745088a2505c62acc617899f097a31440968b3b0d0a13544cc8c1f06ae14dc09d8647062a2cda512c15d0aa60b8c51281ad14221a1409684d5121230cc1598b38944b057495582e3001228444848c5a944312f44cf4a1f82ba4aaa005c0590016060a50dc99f05c528465088c61098a3162133c1550616174c25b41dd8cba07720aec26702ba30ba133c26702ba31da32cc6590589284e042925293fb524464a426785c6057413389fc91971f7c09687c986ca1f22133ca110cde131446582671a4d232e50981a7142219bc2988553123e1374521850d0aae1f94096868523c613544654a13942219bc2628d27142219bc0d382672b0214c425e8a411a0a346423091e32ba9284600482e291f31f8470a80a711f1283667684c5098633ca31ec63d1a11281e6fb8cb293fb05744f58d2a93ef132c65a49f3897a35f24f7c4bd098a) (q (ReplayFast.packedGroup 6 0x16bc04e81eb145a29bc0b741eb8aa20d0a085c0e102160ac410b9605148d042e070837902160ac40f5805303f207fa0eac1d528fd07e6283850917bd07863f191ff02fb51045f6410b82fa0114024866f072e042a0bec1f903c201e4092836702fa01147f28049072e03841a982230a52063c05c8153043d088e11185070a1225444ce8cc28447213c4b3899d23d622e210fc08102d907e60f082b10fe1078603c812506ce07ac0fc8fe50092022c0b68259027205540a991ef03c247fc3b487e3108628dc459906917c614a405c818e842f142c2838bfa84032f1425e8bc683d707ac49b822283cb011456b41d391061b3208ec387023906dea71912b0c861904132898f2a5e1b320cecbd10b322f0a0b1c4bd14c104760f894dc8093012408e8163025a54fc34583ad05e1058e024811d0dae0da40db8045033a012408e86d706d206dc0b181d303ca087c10041d38092047436b8369036e058c0e98a2909962fdc286821683a7074c111823313de29aa119d4930eaa47fc6da8ed719c5088e0f58c0083a71314404419d824a1afca258339068206720d0c45910ba251a08ec049008a04740d0807882530e7454a411d823a0124022807903a62534ac0812906fa007c4b8421f9b1a007ca48837d1469085e6be801f29220df4517420183c20df40ffc01f148d07e61cf84cb099d07ae25e84c517f107865dc84cb1779058e0228a33055e058a0e9c12506ce0ae4a9b41b7857204d4a9b40cd819a091a0d0cf39103a09a415c8339033b530ca78930a823b0474159819d0af658120cec2b305622c8a09fc2b30f61007e23080d3003d04a64fb8cae823b011453f41198276191a026c823270e17342014049808a154c02481250359012602680490232154c0b680790d7e14ac38f881d0d82193c15c865100e606da03cc553008a06b2026c0490dae154c022804d023204a40968125026a058c3d887a911721f8c3f291ff10761d5c08e8e0700f21a742658b4a8253012408c816d008a04a409f878d0272058c3d887a9117215643f18b5323fe55020b1ca8709962a2a09fc553008a0682094c553009a0ae4a25813e8217367c57c84bd098a50ac66c4049833a154c022804d023206b438d812502da058c0a9810b0c9e4e1c2b985cd043e07840248128836f4e1c2e6821e8217154c02281ad036e39940228553035a04940b681b702a604640228553035a049438d804d03a60ce40228553009a06b408c871b024a06740e983410af605b409c950f0216032c985863308561164440954b2b562a320e9c81d2a3e431c33d41b78aa601140d6812502da06740d0c04d02c72744a8f83390576058a0cec2b9070e154c022804d0232311c0d6871b024a397440e952122260d1434689a504d61cb433d41358572515409089c6823301142a98135071e06b409286bf0a5620741a082bd0231059e25e84c51b49058e4e881632a3e509c03993b2826b04d41c780450aa61c840d6812502da535409c8167042e01cc9c385d12bbd059e3d4857b0b26156453f41358aa6011402686d90572515409089c7289604d409fc6bf035904d62a980450572515402686d90242271ca25951f0aa61c840d68129a216080208cce230c8619041328119295e005203cc079165104860bd81b6823b2a345a98f7d16f9042e82e829d0ae650f4863869e809b0d9c0d64045809a011455a810b01b2036c4e382f1023a0f3c366411d808a013408e810b956a234c1c6873d0296059417882cd2a160a5c11986cc808b069c026810b1ede154c9fc80d90252271c022808b010a048436e866f098a130c09a404586d203647b7838d150654dc20e8aa7008a1a24178410b809a04a41b4810b023a1cf40a2814b02ca04fc79e86430c82046455282f1057a2aba09fc369071a2ab43448679151d04d625e8d448253154c48f804c823b036406d89c72965042e15c814d28aa1cf4a5980d9138d01e6a498a0a809b069c3b78079034201342a9810b02d2022c0b58085024204740f581a1009a042c0b4807901160214090811d01020f24337855308d6197434284672be612f425d411d8cde154c235871b025101e60fc8079026a042e02680c50216080203cc04d03f204fc337855300f205a4085811d08d604a674086ba823b19bc36783f9128e1aea085c1a108cd01e602680c5040207e433a8683009a04fc0b3866f034229641c681770d8e042c08e812902ca0b9c17082e9047e069435884f500ae0d3412789c700f207fc1e1955103a64a9c2ab410b83f21a0c2a981a1009a045c09f852d071a05dca59816d068a067408582f5071a05dc17282df03c21ac47c9413f871a053c9608121025252cc2f28045027e12dc944912c83f3088c0fc812905e20114442816d029e10b2111c04d044604840d085530e360a3433742238342154c38d804d018a0e3409482630cde059c111839902d2021c1e686ba87330034a5994950aa61c6c1e6865a844706842a9871b08b211ac111839884c7053c9608bb308f250f424242018aa611bc21541eb85e20f3c38e86d0826b05ac178804503d501360d0804d026a154c10041eba4fe1b320e9c7e50eae1f8c41d81eb165a37dc58d4135809a068432e8685026a098c33784c3097a12ec04585f10486074c1c6817700020b9494282e9069a272c0b64263829e04840948262826b) (ReplayFast.packedGroup 6 0xa942c4815902fa1e6c3ce91ff107620bc15a885b1812051432e828c856b096415881290b1205648ff944117e105f60008bb1180e019c49191fd0545056603c8a9a82530ac403c82bf02fa04a415a812905b605645fb88d7180d0b6e14582e2825304a40bec7e323fe05f454d42b585b60ad43cd42db86f20b361668158856b14dc8ff82b4859b53ac60242bf80f20ac4152812900020afc8ff87690f36210c166835117610b3647482a30622056215fc07905620a940948537056b51043b087f317d104a654b850702510a9615880790fc61fac39b8a9b05620004152806717610a9641d82b105470acc1718b271812097c5dd428fa3fe1e6c033428da6ca19ba140c385070230d2135c15504d313143374263a38a465420f9038828f051c15f425fa8d218cc464410b88ca042a12cc0792555095e3aa882d106105460a8816c83d705ec0f5424786362e4a119c50d0a1229520fcd1ff10760516475954082330c4408c411f814e241a083c13702f2041a06cc1bf070e1e3c014409784be3cf2048c2b316d101e617180d900f202442a9854f1e7a247c12f80970936047c0b281a48283508493a40d983f20b8c03c8f3d0e7a024406d80d9028205120fcc0791e7a02440b2814505c507ae2908503081e23ba0a2c6430c82018424d4079812201e44c5866e821723142ab4079834e01e44a3853102161434a4785570fca1d5c0a281eb288a2f820f5c0011782231c5d2414583f21f9c4d44079834e042c03c81450122053415f855302560b8c11f81eb1a1252445e541eb85620acc0cdd57b164d04ae290800f001a04ac477816d09f201040438948828b213c6669491177501e603c8531028a066c534804509b9066e286948f0aae1fac39b806717950516286800103f20dfc3548609076501e60a2800100f2131453d80451489053e87a84a7236d0516171809105ee00042a981eb0e3a0dc40a786730d0208cc0a280910336069408f847d24e9066e1c682f7012205dc00084f124ea13d427983710a4210fc4d986b1049e18a45554145a8fa0e340bb819b029605140b4830d288e093c358950b0752179c121423381221a04339838d0a4205dc0008553001e0044006944711de1ac427c8629086a11c444186ce829f024404b814f0466544c04841eb812219f404b814f03d608ce278847d034907ae048867d2a25053e0b2849a813f09848bc40978256126a048c1a70122025c5e28091012e091c520409790c2024604b800103d62444085814f0996027c04882a51861027e4888001013e342ca488bcc829f042c0f580971222141c000814f02ba0244aaf87570fca132c155839d1899053e08581eb012e24442838001013e088caaf87570fca0e741588a46813f21c41b882328123053c1c887b51e7a16e41b88bb3013e1a543948425012108ce1c888d32256027c3948bb282b300045d840978466056404b8bc5048f52446824233812e21820acc0971482025c1588a14812f141c085809702b214d4119955f0eae1f9426e8556846700045d2949118e107ae25e866e82b300040f587570fca141c3fc4097821605c4283835502b20574aaf81150eaa1d643ab883b0f121e743f28067097a19bc0a782330daa14d41bd95bf2b6e155c42685bd176611d43c286030882091c1c48309056a1e4404b82810c7e202c407872b0fb2095c357865305b5091e15882ab172d08ce0ae955f0eae1f94283839d0e2d0566085850702b205341198535048e557c08a87570ac21f9418d855728ee1ea2123c00105620acca3b8b188467141c00081eb0eae1f941ce820185622fca0acc507097a19bc10085350446557c08a87570ac21f94188831d0636155c32284c908b2056421887a9142648a2111c001042f0ac45d842018a0e00040f587570f3a1f940fc806713ad07e600089fd176907aeaaf8de71769049644b80668217290c1588a1680f3289c1588a0e808b37dc3ae8066800307ac0858125008a000403c82c71436266415181fe83d70b1c0008a1b0216049402284a1133201e4155820083ab281c524410b858e000450f4045858e000450d84c513320aac6934001808a00040978ad6816f20b441b91ff0e6a02da059c757016502de0cb80b3a3fe1b4c0b981990366002a000c0b3025a000403cc68509350006059807902160ac405980b700f2042c000882d03aa079633784c5180907569b2865d10b6301a085c10b036f19bc024c4c51a4d00068ff80b3025a012403c8001021619bc0b7ced70b25042e292812d074d00061b3810b00024ff205bc0b3022e02cc0248dff0d1604b4166807903aa3ce419c87df008a154c38f86ef1c4502ce02280b3016e04be1588a9a82170d9c15c828f02425154a458028816f0794059c1eb056202cc33784bd17ed02ce0f582b103d6154c0228079021605bc09281b70e3a04bc7f2853706ce085c0fc8c09016e1f8c2ab80b3128d07e61638fe5024a07e44a385370aa64e742ab87e323fe47bc09c805902da0214045808108e600a48cf90bf011e123c478940283d701e4085812503d606dc10fc66f03ff12f468a40b3a21614a4a8f818f06720d0405980b911ca53c40b641eb8216154c022807902de56040f541f99fca04941b3910b0a52063c05980b911ca087a0f5c9691a5505be092852b2a121afc33f85dd0cc257841668339057a))) (q (ReplayFast.packedGroup 6 0x14c44a381450a16155c3f2882f0dc6197413f82ab05ce2acc0588697117a0364086427f928e142c2ab87eb0e6e019c1a8837904fe4e7447480cb0636007c2c98c4b10362dea0a2c0e10e4a036c0a2816f161e363c4988d7281c306dc33780e1025212f4285816f2c0a35f2070c0db0cde0d2c070816f161e0de4518801f1b1d0d2e298816f128e0d2c6b485570fc647fc25e8afb288235f21a5c0db0e1e0634397417d8556318a0b7c1a7036e05f4337819d0a4a036c0a28049024e1c941b5834b0262063c4a7855701621f8c8ff836101b205bc56b436180920d2c56b8c2f129e1ce20cec1b7043d03863e9804881b701241c8819d01b60d841b3836d0c4a29cc6c6850d073a1f943ab89070556029c9168c6081b70d841d380e100920d9c08581b70cde277c0ce8523058e0d143f5873700ce25ec06d8ce2821706dc337853113be29140858cfe874f06dc0b3866e873f345c1ccca2100910d860d380e181c20e441b3836114e50e461b38d2681c3038416883671a4e35c458685090721038695580e106ce067469380490556163c63040e186ce25440708b0d072358146c6437f9446511462140db849252041b6839102ee563c13586db01b6200c37b81df2aa90dc650e835b2a8d0d9e4f1804886b326c401142d18e4a01220dbc0090091067602480090cde131425e8da500920d641ae80090cde131425e819d036e0d9c0d3850b0aa6049c390834523d61f943f5846f105e1cdc85f86e305a2236c58643678e4a36920dbc009036d06760ce83590092002433784c50a16154c1b38a5d2c0a247c4fd4367833a0124004866f098a154c48f836193222c320cec3590092002433784bd098a14c428582c71a2e29140f68cff1a16223c3f2875703390d6602482c706b2278c0d38d930aea29e41ce87e50eae557c3f38dab033a35da1acc35913c62c4c4c88a7906c214242838d770e4a36aa1b0d6051b250d66004866f098a34b21a5cd012b021c944c643458a6213144004023827a07c40114343933e0122199c88f15e50c26298850b03da1ce422c84c502ce21746b842ff8b9a0c2a07ec0d301fa3df217ac4bd1a350b9e29291e685cb119457342e1a85632b216fca252b66314208acda9022a32a216ecd7d2b66323a16dd1e30ec50b261648ca4859b32a463b87ed18d90b266b88dc510ba56cc6d242c586b61f9478487ea857f18f461740b381661e7215acc77104e31b2152d20f15850a8e4138ac8806325ac018427f8a161b4c1bc853702e60d449ce855704fe1f943f5832d105e1cdc47e82c911d107ae0f588ee811302241a5428d868226da140c379050109ae0bc896284b705dc4444259944a304a125c255009104360868658844702d412541ef858e26620f6c465291a53a20ced475120e0444053819d093616b40a0419b90ba11642ab87e50eae20bc0cd41e1814e183c66a419d893649d423d868e833723e42764195a076080a066d1ff02e60e1471380cd0f21057e232948c82b3034c2e34133858a07ba024c04902b2078203cc7f70bb501260ac804904b201e4000813317822a4c5d2850902e614dc23285570fc61f94417815f179e1b4c1ae8e4b0dc62f1432e869708ea0b720afc15900f204cc5498049178214244cb8b9904b206340ce413382b201240af8133129e02b41b0413382660564694417d8a6214dc5694133800201e40ac815f04b205f456b948506de14ac28484650aae1f8c3f28787032a183c37b8c771a5604cc32e8359056e0bfca9e825a832b01e40ac825902fa52140af850908ca155c3f287bf066505f60c682e2826747fc0ac8079196634ac37e813282bf05640248cfc82b305f40ca81590a6e0ac4284815f033607b41a8850906f214dc3f187eb23fe1cdc8f7819929d623a409c80cb177a0c6c4cb8b292af62e820afc50902b20ac40af419b8a1214dc033879f0f8607b20cac2b102b200040ca86910092088c13583790a6e23fc3f187eb23fe1cdc8f7819900ce23a409c80cb17760c6c0cd82e284d714240afc00102bd088e5f2850b2c0a2f720cac17d0446056429b88ff0fd61cdc03387e310760564158825905c60634151417d856201245f0415fac0a2eaa0a2c36f102104a625e8afa809301240948bca809309640248145024e54a20a2c12902be0514ac0839d1a11057e0948259009205f47328927088e0382024c129028a0794337817d02520b6c02441458fc605f40948079028a499c8ff84dd106a342456b80d31efa065409c8cb30a96057a0a2c0790252051456b87e5105e1f8c8ff82591a123d5c193826b024e34a42858efd0dc509ae337812903fd051633787e323fe051476b817d025201e416d81331966349c1359477055e2d5a134c6030c7e102c409417d82fa04a40f0c25901c2349c732826882fb04a40f0817d03cb34a44478d0883c3051409482590b123454695850712d105f60a281290fc647fc695830f1a11051603c8ad7025309641588129028a39940f24159856205620a2c17d025205142dd82b1180e223c5f6417d82fa0ac40f0417d825205142dd82b100f22a7c0be888f152905f61588079025205142dd8a9f04b2049c3f2882f1dfa216a0a2c07904b20ac40948127028a05f41bc8e650cde0b343cd91ff107651046c895a1180905f60008a9115422a7431795290cdd051612c82b10252) (q (ReplayFast.packedGroup 6 0x92a08bc3c5096d007e0d3801f0242045c1688128822f25940d38343022e0574598837b05ca0ecc35481da822f07840dc896506f6069c04b855305ca07fc284894b157e045c3a641ff8092069c1a183b3098a1aa45658909157507860dc86d7023e01240d38175054906e64b28343034e01140ed815d92ca01240d382e502ba1424573415d86f6047c7508633056604f4544413f812e2b3456392b71165048604b880d003f007c168819d06860b440e8942b0b260d0c024811f02ae12f4058c2b31701007e0908343016250ac00f850919890486090801f0162012408f8157027d04864b7801e8163007c2848120803f0d0c00f942b0b26007c0ae811f070e0d0c0248249016205dc23284bd1ac905de08f95ab25064e720aec343003e50ac2c98343016207fa093c6a7001e02ba00fc01f2c0a049a0a8c531012e0d4408c8ce6824f025c6c8401f824e05cc1a18097003e1184069839d0656552c3f181510812340a0a8d2670a621e14255890e824f025c68740b180920dac17380b1024e149408f8249070e051c35394f102a1047e1a1811f02ee06e415c82d70a6207840ae804904660b741bd89e5144614341a58c62837307840dc42dd83c230ba15cc1e1116e0ae216bc1e1097a314215cc53503c2047c0ae84e10aae1f943ab837f06e107860f082ab13d50a1e0a6830a8467025c2a9839a83df025c42b41e1855607bc0bb8097023e057452486df03c106de04b86df036e138c298850b1af207b453d41ef83de0aac14382328517143404b89070eae1f941ce84c51b290a1e02480970aa60e6c698424b812e29da119c049133e025c17a41ef855605dc024899f0a62047c0ae81e5812e2924ab08d030a1a057c4834177834e047e04b811f0ad904a602481258252267a08fc11f000207bc50d83810b2a240c3b187690eae20bc42184bd024a50ac9cb817703ca23b472081171b8a0c2453941e5897a0aac68a417780020d946628d65142235c2092c001012e35d46d4812d11da390493a8dc911f229da08fc125023e05dc1a184bd18a20794631850b0b32312a0f2c4c518c256d40244177823e06e20b7c16f09d9047e09285950ed2210c0f285a3023e05dc286850b00920b444cf83832b6a29d20bbc5071af9047e2ca876910860794a3480d11cbe1d8c09287390466116431b863b0daa14dc0b9824b00920b444cf86a109461e0c203811f0c4a4be208fc459105e047c65382870b05047e22c882f0eae0e042098173023e0d7437188bf07c205da08fca75023e4b12119c5a3009227cc4cf41e5824a025c0f2850d0a0e29dc1688da883cb0e0404b801f1b21074604b83991b51049609281b9188606dc33788b303f21f8a0dcc09718c904960db80970b2a240c06887630ed220bc42181250dbe142c2718d751912260c72f946906ba092c35086a50c6e1b8c37281778cd62302092c0d11206049472f8d731ada1aa434d84bd098601246628d711aca34d41b68135805a19f429193fb05ad04964818121812e35d2087c9750969036e1b5890d2459025e36c855301b60e3c04b800126ae0d94070810f026a043c36c80db012e00041c7935701c2267c29881db024205dc9dc81e5024a264409d8a7513c2142c2ac4177928e16042ab412586662c3a090c3650fc61f940e891ff105e073434c8ea51dae183c3ee410f8db2036c04b8001071e4d5c070899f04920d944e1812102ee069c0928a710466043c3f187e50fd61d5c3df873704fe06e41598b91104e28220dccd09148633f428680ab03723c542bc8d1484ff213c65994451989048604b800113861b6406d838f26ae03844cf812103b6074413f88ed02cd09fe1a284c50a1235c2119c2330689076e4278ac9132232ca0e8c7e323fe3b5c0a5c7bb15ad04d62a7891f156a4cdc11f81a50296059426a8aac8263251c4c94125849218943d281da824309241b2838f039a043c7528c3914e1043e1b281cd1c2e200c75240e186ca048409a82b927fa51544e040978092036c04b899f0a620494653850b021e28ac0f68c8901c2264456186090aae1f9441785710c1e3bb442d865d0eae1f8405387eb0e6e153c0e88c6d060e2d0c70b95a7026209d20e8c0db012e043c51580e11322234c561410f812e0494653850b021e0382098c1d100ae04140d2823f04460c32092c049024a036c1458097133e1314652412581c2025c0db866f0a62322428484650aae1f943ab94451456043e0d38ac32c0a323a070c09718ed036e04b8a2505560d0c2508391012e31dc08b821e812f01244cf85310262036c13f83512b0a043c28680e111a6049425e81ed05ba025c0d085570fca0b143ab882f06ea51d448386e5198a0444053836085bb0b1c16e8cd7111e0dd416241259b1e049467240e1821e143406d80492b0a0d444cf853101c205f416f81a10aae1f943ab882f055651d4483837f0dc61b9408880a70cba0d86307953885bf0b1c16f82dd06ee0b14447434b858a155a087c0e106960d844698a5b109e043c447436181c20c4a1a5c0db2b0a038453a427f8262038406d958504fe0d2c0f0c3b9131a01244cf8531033a05146848521111e1f943ab882f09da241c0f086e486970384521427f81b65614694416f89f21e520a2c50b148607b467e4131a55603860d3804901c205bc1a882c700120dac39281310cde) (ReplayFast.packedGroup 6 0x246c4358695084903960d381ab024219bc00f8925088e12dca4480e50252092409f93d1269e229c4bf8928827f14ac30283c500ee01ac24e813f114e0574228413f8a561274124836b24764a0421986c704825552094c00108e256a4385815b027e4b2c3d581290ed2210c37f804881cb0484337801f124a522425b84470a5618140d5836b077e12740af86710d8e1ba40ae805701ca09442c7846f080a022caaa415f924a12dc1df94370a5610cc4d381050682243446686a682bb19c43748edb00ad007e0d5811f0002184400f81210cde24942a5815f02ba21d431092b52a6209920aec17506d6006c0a886e902b9057e090866f0a960e3c36b81a704920dac23c82e70316388a0aec6570d2626c4146415b800230b43eb8ad482a30004013401f803e051600092b8827f00045588ae516161f1c5784129800251049b08c488243000404b81ab0b09047e0008448812f06ac04b41198562301204bc0011942025c004811f034e0004584800106ba046204bc0970012047c094812500021b7c48089d5037e02e41b581208253000404b81a70012047c36f890113aa06fc0948245028a04fc7bd85151add05160008a9915ca1e64578413f800220b48ff944105622faa094c36b121a04860008249056609dc0118b8c823f00040d38b090012048400481250002025c0d3811f00122c2400081571e41047e08f8129026b00046df4129812e0634024411f834e047a092c0011ea504860008351023314f408c8cde823f00240008b09000236f40008351063a23a43cd91ff28823622086c7150939042e0008584812f025c0d580d98002317204bc2ab003d01260008dc0803f00040d58d2080133484000c0490002047c094876f06860d9406c810b001248d4458883f111e37dc66640098216142c00480d900920d0c2a980970dbe1c740ad801f14e627740b1410b81b200241bd8343021614340868df70d5220fc10283b2821b0364024800102521dbc04b855319ca0fac662893504fd042e00480d900920d0c00f80970aa6042c6fb88430f8612f445982b3098a043438e8a6513ba29e2086c0490002007c04b855307d6294c4658a0482170124094876f109d0026024800100120d0c04b855302161b7c38e84c5043e2774693410b9a5206e428680d900920004094876f068614c404b855307d6253c0f0855681b301241a180970aa6036436f871d098a07444ee8dc681b3025c6e480d90242143402483430a62000404b855307d635d423289e681b3025c69540a58dae09ac07040498092049405283430a62042c08688c301b23222024c10d014a329c1a185310092143409280a50466244c2ab87e50eae0124052823318ee51146444125814a0e6464c410d814a007c515410b814a025c65440d98a4214340cd40a5814a042c08681250092002406c850d068612f4298813506f60b142ab888f034235f209ac135043d04c61598b6a81b30d0c25e8049023e154c694804513222c3c6d38ce5028e0534095823f04460362092c0a50216043409283430a62007c09f837b058a04c209fc01f028904964638d72821b0494086810b03a204d6290850d068614c40cd4125814a025c6e4410d82160d6c28683430a62029404b810d03da35d2086c01f012e35ec0af887e82170d0c261810b014a0484086801f149a007c0dc89e10f720acc2f88a08821b007c53a410b86861314298810b0a1a0294086841302a2349c6e282c906f611641a5410d8a1a0d14693810d06f60b146e2410d803e025c0db8dca8217007c3828342814b0494052810b00920d0c26284bd008a04340ae8cd72b6a231c662410d808a338a085c10b014a049409a835b0a1a14d408f80490686002410f85230cfa56d409f825b021a12640888183128e523209fc8c705c204fa09ac135003e025c0248343097a075452088432b6a1f0c4598a3c826b007c1b38a44824b04d4286811f070e0294024834306da09242618167033a0494ada92bf0cfa186c9fd81d310063a040fe8177050e2b72092c11f009209241b681db0c4a445c4c88125029a51dcaaa41db868612f44638d64833b01241a184c306da067495f867d0c364fec0e98cf082cf0d0c2628049026a029408581670466148c1bd811f04920db42868387012e154c38f91eb0de649847508677116a200a085c343098a012400f839f0466042a09ac343098612f400f8049026a29841b6867d257e186c9fd81d3149904d626281da814b0d0c0528121098a12f409a84bd098a14c4052812106b6143408f804902a20a9412d810d03ca148c33e84990222060c0f7948c83cb025c6d44151812e371a09ac531003e07fc02481352b6a26440f24135812e054468d40a58686092c29884bd09860a2c09a850d023e025c024836d04920a940a681ef0aae1f943ab890728ea029c088816d014a149c11986250c0a352413c80870116078a052c14d0a1a51d4088816d120e029c08f804904d609241ad80970ea235ac69b867d010e004cae1823f01490a9604b8b10851713142508135012e367c024828b046602ac6bc424b826a14dc0248343097a264400f809703ca08cc68d41ff812e26446974135803e025c024834306da131425e84c314f6299c09a8a5083c31f8c3f2883b0eae37dc13f41db803e29ca0dcc01f14850576022884e8253007c9554121803e))))) (q (q (q (ReplayFast.packedGroup 6 0x115a0bbcbcb06f207044258c0902ee301ca2d871500460acc59381890ec61d5caaf959317ed062629e8ef91a26065c065957f173d05de5e585190556170c5cf825f05662c9a0bac12117fd056635e91de81934a042ef403791523df2015c03701920d1c19a802b0c1e39c206ec17909ee13f40bd8989005100060f781590012042c000811f055603741ac812482b3042c0f640dd83720c7412c40b78a32222a059c6c503c9025e1f387a3249e0752013c5ff1255008e011819b1585008e05980dd18ee009c0bb8023193e32943898ca9285631b405b8c99012e0aac1589469182a2ec4319813d02e902de05b8026823711e428f86d70a8a235444685030c0e21cc1de88210b9e3b42013cc77031e03740138ca7023605643cb8ca882b31be40c44027823632940138c9f016628ac0c692250311046e06e8027193e31dc0ac8ca7023632a414f818e82b331dc0598a2b036a1d8c3ab94451912011c10b411b98ee02cc51580dd0316046c64c402798ee009c0ac8ca918ee0de40598a2b0ec61da43ab882f108651146449397194a07cc5d88047194e146409f41f3856231da0accc77016628ac06e8547036a1d8c3ab94451912056428e856682b302cc51587630eae511464480dd08d2320447a8158836b009c63b41598ece1ccc0ac8c8e800300040da41ef800218420f6c00104d907960008e7c83c3000493241db800249a20eac00109a1074e00084d283a3000426b41cf80022c220e0c001180506fe0008d888373000462f41b7800235ba0d8c0011b4106860008cde833b00046de418b870a150c41487630b0e065a0bbc001194215145158c770046329438a8713194e32a408d8c990a3611e47178256823728ac28c835506f2247427282ab0b860ac4a3485bd02ee31b49bf86a30f42385433485ff0c2d02de0008487194224740cd8ac3031619bc29e8121145631dc011837906aa329438a8713194e046c654851909ca02dc2e186a50d421e842aa9468831731dc0008479194215140cd8ac30a36121c1bc80b9004628ac65283550e2a1c4c6538ca90a32150c0c5419b800206a4650418b816e38bc3aa8830816700040d58ca0804f51046474023800231dc650818b19521c4465386b3004e28ac1588bb101662d0c0c68023031f0aac60a418d800231dc1bc8ca118da0ad43c083170f3a327ca098829193102ce1bc8321282602cc2a08c8e8047007401194650bf9062e0c5817718ed062e00086f919420b340d58a2a831331dc6548ca5004e28ac166817785560ac460a8bb102ae05d61598b42812f31dc04b8a2b02db144c2e14167825a1a2c24c415d82ba168410790e3094e45ba0aed0cb221d056e0329048803b0e1c0f8801d027a47e40ad401d803a05720b1c0992b4905760ae83311036517447d415f86f606c20aec13d103607c412480990d0e56f498895a503be073c9df85a70479056e1248c6b245905262d393be8287147c38a8566827f55b447e4133826630ba093c13f024e24bc617413f824e17c4099c2a916ad049e49785f1084d043628f810c803f0e3c3c9401d803e007415d8698824700045c640958a761b540b8851906be13648ff883b2a82389c70394690d4a12b43c28095089609a208dc3551586329c28c80b71c2903960008a6c81bb000465040cfa82602ce1bc851906aa4b9c32380b30f35030e97c86e9092902e600081ab1a4202be00f81ab0249012e3a38002804f06ac01340438232349a013c1510e42000401381210cde010c00f804b017225f42fd85cb29c202ba05cc1210cde1c7c2a5804311be007c025836f0a561b5c0ba80b901860e3ca6b94f7047207cc0f880cf02da1afc4938149026611fc2f092bd0e19033e1b781750246046c0b28029049e242a061c01f05c502e60b4808b019d010e000801f024219bc06e804302d205ac35f80c304da04fc43b808101724c5c000813f04da55ec07240c381ba007c025816b024e0204090866f0e3e152c0a186bf02d2010c1b7817504760b8c1c781f503e2030c05c848111c5030e061809b1215050e06e816b011604fc00f804b024f007c090866f1cca00040ad8861038208ba06ec01f00960374121813e81bb050c00f804b0002090c06e81271fd60fa48b34143824219bc202840107820efc0a1415b80022f220a1c1210cde1c7c237854b124e05b40918189023600a420792550dd2050a09fc001036a348c63a831f16a9049e0008cef17ae0ab45b340e580022e7206dc7f501e603ec7da40af84721d14121401f8002069c05780e5024219bc402801f027e09241b581210cde05d41c7912b25da4c2c94786410526036c13b87fb0c4e14a427d401f824219bc00f80af100a039412481a703560dac29589250b1e12dc237930b031e05ac0a881270eee27143664127880a494c455827081cb02bc0d380e2815f000407280af03560484337854b02b6049c0b4816502923d9c48684730ee9056e0d581210cde054c25b806b015e11c42f5816c815f000405780e581ca04fe0d58900815f02bc07281210cde0dac0ba86d9071e152c8959437024e19040aa816502923d9c331862701b502be07280af035604a60008900815f03940d581210cde007c1b5854b286e04a40938165029224340c784e909d628ec057813f00020a9a09fc1cf0e01049e25a948912ba12040934129aae2) (ReplayFast.packedGroup 6 0x4c40a28ade8263036400081ab149a0aac61e81351976055c098413581b2000418889bd00ce21bc337879b05aa351a06cc001028a051c06c8add026a05ba0a3c145029a29340a38d5315ba1fb40b7c2ab197630ec1588bd902a3055c0484147828e00020a6c001127e48a20a3c8e7245105160d48000826b354c00087ed019904ae8ff883b2a82568409c88f30cdd04a66a58d4310523552091c0ab006103660d480d915b9047e27495e682173f842548fc681b300c4072945b00460d441bc80d9149903960d5818e81b337ec69e40cd8356293205cd05301e64382051c38f28ad018603893de8093008c0da8dc50cda3692004c30120a5001e051834c8003012406681a100120dd4003811f00021b7c08580b901ca1754018806105620782030c049000e047c08580b90012000401180e5019a06841ba85d50062067416c81b1028a0acc1588eed0246070470b8061222d001e08581510e1e04d406681a100120dd401180b9056e0c4403380e50f16001c3ce85190baa06c4307913b006214840b74049819a068402480d90de237dc4228737019a0684004810b024b019c01140d98092036409281cf0a86002406681a102163bd41478022824b03340d081a70012042c072802300ce1e743ab898b2abe06c206cc1e501b2032c0df80d3283a073a066c0cd021606b2066c1ed019a0e240a6873d03b62584a3381dd0011033602481ed037e14fc004837b019a1d5441d86ff05660494319813d024503360f78129001207b40a6810b0046063c072835b02a2557c3f381b1019a051c13d8521025656d40bb81a5015213c4449817e83db03640f2c2ab00110776159812283b70d04a8b41ad817206b20dcc9af225906de6e38e07161906d633286671b4d063e08580b8831b17043d7418b806202ac52140ad815602b450b4097891e025a0afc5f5135a17ea089c2bf1a5503464579172819f129425390fa8127147c4da4035a2d245e420c902e8063044c0118cfd006235b4049803501a2331201ac1b7006235b40498cfd036a06dc08980230356295401a831516ea0dd4a2d8d730a320d5476b853d02761d8c97b8757105e0444a4387e117c2029c0e684d50dce3ac2049c1b7035633f46b880931aea057c0c581b7022606ac52a81a907162b9c14483790a7a033c6b9415f812635d40db8317064233145ba838b05120ac41558be1003a310a049c1b70226008c0d58a5506aa14ec34d818f062e0c8415882ab198a2dd45f08c43014a0072018c1b719fa00c46b880931aea06d40db8113004606ac52a87ed198a0aac0aa93a91885024e6b881b70226008c0d58cfd1cea33140dc8375062e3594a098d730f2e25ca018c1b70a8a024c6ba87130d9e049c236803109d2233a049c1b70226008c0d58a55006a024c662831516ea516c6b9851906aa0ac45f081a915ce54f49bf875503ba1b8a089c2c719fa033601181b7035629540af8d6d031a06a4573837903b635c401a831b16ea03346b2955f0eaa47fc99a8ef91886032c40d81ec819b25cc0db80cd0225076e0af8d6d036e06340d48ae706f206ac52a862f135635d4a248d72831b057c6b681b70356331418880351ae2062e0dc84c11ac9057e0af8d71036e06ac52a82ab0566310c5ba818b1aea0e3c0d4828915ce35cc1bc89aa831735c452a81b72b6e1e6c3ce883b0eae557c6b281b90352097c573415f806a0c440498cc482270ac401a8be1063600745ba40d185560ac4621816117c1024e0db809301a2008c30a897319f903460aa81b70a8a4d346b287fb03522b9c4258d752abe1d548ff8e2719fa06dc0d48ae706362dd40f880d1188500d60db81db004600d46b9851f0e2a33f4089856b0356359452a81e5198a0554158815e8227062c0898cc4831706dc0d58a551ada06a457381db0046062c9058d64822733f40ed8023036e00d46b981a915ce06ac52a87150a3e212c6ba81131aca557c3aa91ff2a820ac409c815f831a2f82089c1b7019b1c5449d81ec806b076c01181b719fa00d442581ab198a29540c581e51ac900d60db8035012706ac52a403599fa35d40ed802306f60d741c9879d105e392c6b2879b23fe1b4c4c181b702e214640af856110b2001c414803502260b2c6b6832d035214ec049825d0c022b9c9b080cc83b706dc0d58a5503b633f209fc519082a1e74417813e83cb06dc28784db1ae619749ed81ec83b706dca2d8d7305620aac5f08c4306ca06a43758ae6831733f452a81f303ca008c0ed8ae7031626f46b641e5836e0dd41aa86850bae35b40f2937083e70c4418a802316ea04b434284d503db0ac45f041e5a3fe06dc76b81b4831706dc2b58d73031635d414f897283b706a40db41b999fa331452a8d710372008c1ba81b7135607940ed8d75085e06d20f2c375135635cc0db81a915ce1fb41818d75023635b20dcccc519fa35c418b837514aa06dc0dc81a90fbe2b9c6b988590f0219742eb866e837335c40db81b519fa0d5418b95590f3a06dc3f687811aea19bc41481da836b06a4573419b878e173c451402d8e2a00b20c7c37b2875063624e82ff0d9d06260048d270e2a34a20bbc1a9038105d60e0817503522a6a0bacbcb02ea285c5ff818902ee2eea0c4c3550a7a070476b87630ece1d5c399875117c21474a158c090e26233c3e5845917b22fb41db80d311ea)) (q (ReplayFast.packedGroup 6 0x402c1078ff68043051400081ab00320084058804f049e00044a285f70b9607bc33784b7019e01bc24781cf02ca3f02067c0f5012207b4818404f84de04cc02792ed218e093c09982490162033c0738091091e12347e19007026e510c90b40e79fe603d481a40cf8382083c037c5651fed013e12d8fb7041e3ef2016c1450002006401080e72446093c099846d04921474a618339065e0cfc1c789850aca156c0b5827104ee189421495732c1a140c177829b0caa1a3482186ce8043008400c806f009e00b4077811e809f013c037802100320004113844502d219bc067825701d609ea027c04f08d9047e01681ed01ea405a027c0210002146c00c81ab028a093c09982490aca0a5c023832f071e047c138812d009e0502096c4790cde13e4000851b003206ac0a2846d087a093c312811f051500b601680eb1f72073c7db406f8042000409989c9089e1514280402d9f52073c7d540218196116400081ab028a093c099824900420db44dc802d0f2e1894037810a8043093c00c80010356051423690c72446047c0a0812d004209d4a0689188043093c099824901ce188c214939304e20cdc0f5866f051624bc0bf86430aca00820a0c24f026605049a886230c3a13c423c847b00ae19bca56828a823f0acc6848ad7148632cc6948f7d0a320d8c3b18757105e060c08881410dce126a037c2b3031601ba00cc0010356051412e801911f5042e0858a85168a2d747668b5882172e545a78a0915121fb45c8401984ba051486380010032159412e814500024c2c03880e3014e032c0368019003e042a01bcb4f14122e4c01b8b7a82171164037807d851612dc337406f856601f456b873f1a55006612e8001028a0a1c985807100da01bc28e8019023e159c0eb85470cde449c328841104120a2a00cc25d028a00049858071050e04d40d5931d0032038c124806d00de4ce40e4838f096e03460a2866f01a20a2c03e821102150a2e5ca8b4f28562a22143c04126d5097600081ab028a09741438dd885130a2484881e121150a260d381e521110a1e020808d00d601a4099826f04920a6ca61838f208609ee13d9081041e422a13dc1cf03ca421212ec25d04f30514137c26904db34240698ad684d30acc132cb7b01a62a2212ec00104ba04cc12dc09103da0704840825b2109097600081331f6e073c1078fb91f7a096e41185fb053624bc821425984b21af435a907a84b34274361907c84af0794107903084a740cc10790388243048433740e9ab9e03a2128c97b1a4d04ce2138132849f18ac126c2b3055e2f2a058c0b11a29082603e82090215092e7ea81d083d7151412940d1895e129c06840c38e22011a041c6d7018607ac24a840d01061b22122c2b31a4d05e60bd81790025090e1768f56848309040f081cf233509068c781b5236908fe89081cf223108f68ee820f235908ee1e885d883ab0f440ea41d187a20742119c3d1076108be1e892e4843f0f441dd421787a2178a048c3e90121083e1f3809080fb01f4048420588c602420ffc45f012107f6266809083f70f9404841f5874a02420f9c3ef012107c6263809083df12fc04841ed87be02420f2c3dd012107861ed809083bb0f6404841db87ae02420e7c3d5012107061f88090834f0fb404840cf819e069a0dfc3172135043e2a5810e833704240cd411b8e22046a0b3c52302cd063602d818c802b054400a41ada8b60002005c3630015052628c84ec81db03b493b4109800206ac000829f037e0b8c08488e708da0a82084c001038206fc084833b065e0a7c4518713035a152c36c82e3039e0524236803882930244afd81490ac5073e0d486950d9507060008109067a1c4c0d6854b1c561b3c36584e909f211e40fd41bf8002049c00087130d9d06d61f180908363115c26f8452835b000438981ad0d9e049c45185c902120cbc19c95830bee1b2c1748165096e05ac9a78238801306c4004905905f241f2004c2fb001106c68289070835b0a7c451871303621b3c9bb81ac83631c4c0848339065e228c36781270b9217dc34182f2835b093417141a988f214040f541a7a1e212a48dd41a58626290a0d0c51d000101de03b8000833b146c00040778ba601dc424418f81e63ec20c2c2b3055230ba0bfc0910be60f1c2b441779446297c4fc415f82be00e601c8405012105be20d93f682a3147c000414d876e02420a3c0352052105c815413587fe15bc04841318ad20242094c3a301210386290851906c61d5c41784ed030a385427c89d28123024467840d981565632066c479278d02463a082b117b20004066814515ba0004048838f05120de4094866f01c203643cd91ff1dae32ec4258d531aaa26ac64040e1800a0d949ab80e10ec648d46aa40e1800a3b5c0708cba825300041c78289053e354c09881290f361e740a391ff1052510409a4129800a209c094414780020a7c6a9879b0f3a47fc4179441026a20ac69c4135871e0a2469f413180020a7c6a980d90f3a1d5c417813107421e8430641318262036606c8022826300043cd879d23fe20a4a208d3e812302446ab4129838e32ea06cc00100ce1c246a9884b1975024691480d91aaa000406680910252008c1b281cd0e8209bc1914129800206ac5268131028a04a465d8add0556054461d4129ab660364000804500ce04a43ce413181b2) (q (ReplayFast.packedGroup 6 0x473c8ab803f28521db43258063225a40044f8800280c702f402585a7013e45e42d491cf0b56080c1039197007e50a43b6864b22ae46c403183af26b2042a09dd14923320634841409f8b5602f402582030b4e16a42f785730b22081c1308239225a027c3b6864b103204ec0a0827d050a05140714141840e098404f876d0c96050489f83af22d905061038261013e1dc4403876d0c9605041d79189236a46cc167818d27864e848448023206e104c45d8a6e827715cc896923920c21be413e813b028345240e7914e82770ebc8db916d236a1adc17d85c50d55027e04f81c52be24592085c27d20c2473204fc03f00a2027ca148261239d01be80780912359012e2f7804b028201bc085934f00c9042e7f18091229901be2f78141009615cc11a912d229a073c8a9406580de07b404891928097079c02585ef0b4e16a40a085ab047217b4032813b20fe042c830406588e211b428e8065028a032a09dd07f05360942065d30b251e10f2025c1e70bda032c02582510217169c2f6810b0085012e0f3804b0276032c2f785ab08e2169c2d4814127de053c91c906102160e3c14b9287180e2f2c011831d2309053e06581e70536051e0a280d4828317bc99e413b819616ac2f784710b4e16a42f682610562051c14d803724720d241c78141052e4a1c0118565112234a2025c5730bde079c2d58239225a11b420985a70b5217b42c882070276012c0a0414784aa0b8a0a0c255008504ee141813b234e073c8df413b827646348b4911b075e0b3c7b1413b839e12348919171059e072a096c5650001047e08f8ff103da462208fc091039e3fe2085c037110d007e410801f20c102f62f780bd01fb081401840bd8bde07fc05e80fb97da0ac468440bd8bda169c22c85ef03fe363421c80a70e7616a405e911714b6363c1b187e10ebe20e48b092211afa1d4c01140f59b0a363c0ba8a5b012a3642077d0d31f9a083486d40dba6561c32068c0311b1e184c5f64007800e140a01ac03502de051a05fc35506a6285a058c0b1233e07cc7fb40b1836a0244802407da5ba4b9a039c215064501b63d08e151d8a218a026c81b049218941b6826b03bd00de19793ae805f409406c402d8f820362010c02101e6053c25484a521dd008603984a9094a4152004c02d0266002400081ab028a00640b4802f08d215941378021003e0acc0588cb31a5600dc0268846805b00240a2806d261600b2039d08d094e4162004c009000206ac0a28133029600dc1378073003e042c05f82b31d9a32ca039c0010aca0514016801900e64c2c032807107f901ce1278133049205141378009006e00bc03994c305360e3c9fa9078801300040a28133029609bc49780b100fa01cc14d80090c6647a467340b1828a052c099802d000206ac00c846911f6008405882b306e6290c6848031112a37ec0118363035a34a205fc0010356051408582b31a5501f600c807d0cde032c00081ab028a00b447d90c701321f2c05f88e701a101f60a2807d013200b2068c145029600040d5828b056632cc6958d29148604ec0c986a90ec61f6c87a407da86e037a026c03700420acc18c8cb2806f09145c8402f81b609e40998073049e092414b838f005e034400081ab028a0134108807d006e042a068cfb301e63f7a026c21105f22d3a01bc13300e6093c1248297071e0514017803701b619bc13c8fb304220a2a01bc6b3005e036c00c804d028a1dd405384a103a21f3c325826f02660a6c13e8001035605147d98211075e00dc7dc407d831e3f2a039c823028a000400c81ab00e6093c09982b30492290c56b807d01a20a442e894c3021a1dd409a8d29014e049c3f0826f282234aa068ccb3028a2b5c00081ab148604cc127802f287e00b41378d091a56029c71380fd08ba1d8c018875711ce1f84694407d9966051456b8133049e0064411807d1a4e34ac34e826f1cbd033e023803080e704cc1278019028a208c039807d04de042a03ec249071e530c1fe4073803200040a2804d00fa1f2c010404d82d201cc026407d828a208c03e402f80f60064017882307f900be03d80db045204cc13e824f049200040d5814501de03ec07a906f05360a5c1c7810b006e422440a959720ae00bc0b2904c806f093c2e7810d006e2a22058c0c504921d0a016c145000206ac00c802d019e093c09980d1169e28245448b7b17263df43b1875720da04442fc80b12abe039e16d8022819f00b40a2800103560064159824f0266342456b8cb31efa1d8c0688a43019e34a2068c249090618949d140cf8eae04cc127800120da04442fc80b12abe4f64011402d828a00040d5824f026600841598d0915ae290c659803106fa3df46fd8763069e1efc916860f01b100865ab8031169e28245448b7b06ea234200cc021003200b43ba80cf1046558c09a40cf804200b401c8133049e092400c8021005a1dd40678299065e09c413b8985028a17ec9d880d10eca06b486840d18266093c1248019004200b43ba80cf053226149d885cb071e00040a29263251e4edc03680d0819f068c09a894527b900b6099824f0492008400c8145005a033c073832f052a2614138849129e609bc14440e7849e04cc1249223298500b6124960d00d24a6c138808d065e003c4294021805a0082067c24905360a64a67897880df3fdc0e78ffc809f) (ReplayFast.packedGroup 6 0xa007c1ef050e09e2003c02d000e5454016800f0c4a00ac03980cd002204e40aa809d002d00460518011005a003c30f861903de01cc06e40cd81460044016800f0c3e18640f78073019a037627795310bd1033601580d301460044016800f0c4a001c039814502a6033412c8042819b186431286d7034207bc94790c701ba140c23f85e9049d028e008802d001e1894015807312da0a0ca16813902d2010c04e81ff023d0276109809d0402343a04ed5410ed2210c703869d1999005e5f782b11a15004601c8169096e0044016800f007218940a2806b225a059413b930b03720b8a008c039005a003c312808b049d003e008802d001e188c2d3803902d605a42b9912d2b32093a008c00f000e16bc2d3803902d60bc403983fb00920902007c02d03de06840e580730e3203340518703002e02ec00793b704ed003e0a290c7005a02ec0068011001e187400380730b9e1134945864903d2004c19880ed02bd005e01681ef0db2001c00b844d08fe041404e4017805a07bc0d086d9028a4edc25884b7130211fc00b88e4814700b40f781a1039601cc38c80cd0db2001c0a280a32a46038c19c822303d2256c0b289810256125c472811682cb07bc27c93b71c56172c01c412b819a00b405d8276819b48fc01681ef0342072c0398719018f028c17140c1871e0b8a00bc01712b605f424b409d813a01cc0f788e5005212cc1e08214813b06840bd9226800f07bc01681a1039601cc2d686e90e321b6404e93490c624cc43468fe506ca11fc144816502a60bac0ec849700523a340cf8006813b07bc01681a1039601cc37487190db206a2016c07303de0274063802d0469027601880e50c1e01cc0668d270516090c51f80ab0256031404e80c11a1904ae81e86c3205502760f780cd0426343c0728a3f0156183c039802b1a4e0a2c04e8c710fce1d543ad91ff1c5e04ac3e0954108fe34142118139100624cc0944243819a00ac30780e51486036606c87bd0f8a47fc3af8242851700c422e8d08850f05949a6402d8dd218b44aa802c819b00ac30780e5019a00c413f8a5b28821d8c417858d14e909fe1bc83551bf603046c740cd806200ac03980e5019a29cc0c5c37906aa37ec6c640cd842600ac1bc80cd06aa511415585d51bf61d5462583171b2203ae37e8ccc819b084c015814501ca29dc52d817701a651041588ecd23fe285c427879b013a055c159870914010276310861b03de05440e586ed0dd201cc04e815f02d605a417784ef057a45ec02b893301f9027631081ef02a2072c374861b00e639640e682bd05e2015c0b5816512820a1a016c1ef019900ae016827f034203ac0f7828b051a0a3c0c583c1013a00ac281409d828a0272147c1ef09610a360f78169255212ca145c27f028a00e4045814a84ff03ac0398215822a00e40d2c1ef1c5504560f78987000503ae07581450c1e039427c802d034a084c3128114834b2c3c4fc93e5014e09da016c14501d6183c0728b1104262b5c4fc8031015626ec9f2875b005a2bda0bec2d301c5045656d82b11541031e43c80c702a2072a075c14515ae04541bd8073028a039458780eb0062189409741158df201cc0a2860f03de1b7c38c81cb0a0a06847bd862d105a20dc41d8735029624f400e8b0d15e644d413f40eb961a27e42ea812f127a0c5c18e8ac9014a008a039c1450c1e03940be828b01d604bc4fc814b27ca01cc09180232b66217457d40eb82fa0a2c1ab82b10566183c072811501d6282450b81a502ae213c9bf8f7b0dc2144432e821514c1045614582b1056605f4307810901ca29dc6048b9527ca0eac039812310ba0452145c14515ae0394307810902fa34ac52180eba7ca3854075895e82fb07bc0a18d2903de050c0be82b305622e4c60381ef0286039453a8145161e04246e4815719ca0a2c8ff830f1b1d0a2e12483550eaa1e6c3a880670062008c30e86231fca486444d8b21115909e623c8278813b4a3c04e8774851307bca98428780720a0e27f8002819b0674066427b818a026c8fb423f8b521b2a050c21d045608fa000c0a10001018e03180008127024c000401f803e000213cd3510001030e0618000825704ac0004277a4c60002138d32d00010096012800084df0c14000419b83360002135d4310001097647380008237046c0004127824e00020a1c1430001096e4978000821b043400042578f960002128c821000109163cb80008473233c000423590aa0002114c84b00010856434800084270a840004211a24e0002104d323000107ce935800083df151400041ed8a8e00020f5c7110001079e2a4800083bf11a400041dd8e2a00020ebc7130001072e2b380008393157400041c58002159402740a3814600020dec38f01790326000851d0b9203220d5c8bb0011056e0ad930a834701ac9ef418f880204c20c5c5a7113d060e0ae82250416436a001c5fb000617ca0bfc1bd045222620b7cfdb02de08a410981dd227905be0e788a4804f385401387a080e301c494740a181420264935404f809e070404891a4829f07cc0f081b51fdd050687984a92385042e1ba8850817b236400185fa813f17ec00192da80c714749c8401f8b9217dc8219339003d012e45d8022800702f402585ef00064d3c11a811e800716ac05e804b0406169c2d485ef0ae6081c04f9179232e)))) (q (q (ReplayFast.packedGroup 6 0x30241588d2a803f07bc012401b802615dc103815e802f0d8c694401380a2081c009801703be05141fd8043018a16ac4418179000221940c292e90535005e0098051040e005ca6780410085005e0098051040e006c0218017030a583400f829a8037004c0288185006e006c020c12d00c900de0288207003e00b6096802c8037583414d4013840e004c00d85cd006e17ec2fb93b1047e04b404740378082004c00d8227028a081c0348001010e077c2e6935f070e05ac126824912b6088c24b829d0e7603da00dc0410026081c0c2824d0492015c0ef8179028a000414d8037052e032419c801a800300049014057803e0a6c14c838d2445010602880430026014410381df0082015c337896d02a6127c0ef816e80af077c250809a808312dc0ef809a802701440c78169002219bc009804100a2081c0a2951d00ae01a404681df0f4e087407f80b901e6022a02bc15d00ae089410c90c9220d015e02b81830416129c8a84057a242129c86940138026077c07f805700b6087407c902680b703e481640578456088407c902080270144050801280a3081c028805700b6172c0f98209081a220c9f94057849a01ac02881df0342081c05d80b500b6172c4ad873b23da08444418057012603349e28823021e1c62066d2a902fd016e035805b00224f142c5406b840e0144066806a818b068406240cd83be06842e585ab00ae031620691ed0ca209da035c05100b601ac0088145278a068c0c2829b0002037a02dc05103be00e2028c20700b653cc028405b819a016c0088051819a014202dd34f27a61de4337805b018a12a410781c11fe903369a782072552172c2fb85ab02fd010e1fe8042819707ac05640c581de12a4804915d041a44c205bc2b3148502b604f8250814707bc0d4409d8266483c127409b825a013c04bd5dd00c9023e21c827100425774a1694888117129c83a400b8a320d8c369853d02e61a6c1c280b720c6568472f883f10861d5c1f087690016065a042cdfb142d016e02d81c101dd02060d0843a80ff0d8c06985110da605cc1c2830f23d237ec3b186390c6a1d5c41783e10dc6197c0364019803201e622e80308033116400c828b028a084c072803115e6296c6c894450eaa47fc03f40198062117414580e514b60064666814500f22bca03fc0f31c4d01e6145845d04fe0acc15580d100f20074625401988b2039422e8a5b288a1d5c3ce8d8f06ae03f415995fd00f20064045925280f300c422e8b7a80bf43dc0fd90fc80b73f241078fcc80b300e40ef8051838a00e2024c541029a21040c9403d82a24982009c03d002500860218011008619bc0a2951d02d20082021c14f023d00fe0f6825b037900f601e81cf22cd00f61da81db013500ee1618a228027004c8b7402b80b6207a00cc03108ba3632009c20f22c50046015801112da0062008d4e1005605a40b5814509420fdc04383f5000e0044009803d216600ec079904a807742cc0ad80f92039004e00894e107ea0fdc0a29165002641cc0ad80f92051004e00894e107ea03cc8b24011a9c20fdc0b4816b0942004401f804321d60404009914b05f2017c12586bd2345004e250816b02d253841fb8011007e05140158179008643ac08083bf0c160bdc43b8013011e012484286ad00b21d3c12586c3234221ec88c81af00761c9a024c3f507ee46540ad80f9206900fe01f90b6802353840088043894200fe36281d10faa1ffc1158216802312840b4802b07ee021c1fa8007007a05ac85e90c1082e00448579535007e1eb4398807e802305ac250816900560fdc04383f5000e00f485e90c10022430c20b90a502f201ac2d88042802321b43618010808743042ce83bf09421dec85882f900be010c0e886bd2189010e3e887cf24be12e49c1822e807b123c04b803d03aa1f4492f8749046616442d2859d21f244bc9de82c703c500d6016812d002f00d40d38016806b00d40f081b5231500d604e9194805b00b40e7820f237900ae0b484b70102021404580a300f200ac096816b04f2051495486cf0092011c021803500a102a65e580a914850126945857d0ae64aa4367943d015a18a424b80e32436012411e40ad8342032c24b89c905c5028e003802b0e76069204dc1e522c501e624081a480a345ac36291a4806b083c0ac917e805b464c0f291a4805700ac045846c805705ac13c80310116104c0428207000e0394102802b046e080c0d7802d03ea04a401a825504ea0144ade95a502c6026c13d876d0ee6023c139813725220db403c9077216605a406b90e080f312840e986b30d7a1b0c31891d4806b022c0728007040e02142098205005608dc0168129040625b425080c5032a00d40288bb90ee62f14948831703a500b62099165005a40cc13a80ac805b465c1018261035e56f4ad2816304f6023c8418137216a00ec0e181690eda035c874402b811602040158205005a4f4400b402d811608140158081232a073c9e891ae8057022c102841312da001c072802b02c6094c13180ab002e083c9a79149233a298c8b2402b81160814103802b040600b403c934f002e02760e791ae80f3104c1078263238e455484880c5031a0954326402da332465c8ca8017269e04ec8ce864b0d7201e2015c08b040a08c414d828518a204a40a39082802f079410791888023493c0e840038b96) (q (ReplayFast.packedGroup 6 0x1d5c08c89db14e6012c0308031056637140248b90809f00ac6c6811901ca012c018806901863712024c15706da18946718ea500ce013a015c0e51a4e290c015803101562b5c00c8d0904da012469583851bf62254002805b835a008a024c4090a820424114866f1966064c0248767024e167a015c0e515ae349c0d08d0904da016c69581d7021208e411482570cde11640158cb280b7290c4a98ad7061e47a472f87630c6a18e43ab882f00c234a40d6825d00b6008c05481871a2900ae0a6802a803b104c00e406f87a6318c18791ff0f360ac41598b93180e055c90d812519c901863d0865300c101b68ff8d091b1e0d7c0218bec80d737246958d9116220de47ab82b100863022034ca73161a51040218118809729cc0c58b0c803b51143af88390eae1e740a58b0f003a1e84564865d00ce012a031c0a72491015646e805480b307ac1229247026500d601a8069013e031a016c063005900fe01f811b006900fe02c8069007e0b8a034c03b00d6063a02cc1090196016201ac03b27a600d40608069017901ae06080da80d3096c1714063800201d49e88250805300a424b809900c5019601d81a103be1cec041400180760094000401f803e0002030d4e900d9017e07280b680bb077c42e404586aa011202dc1dd2b2501560a8849c80a305443db4041833a125201dc05100aa0d54020803b03de19bc0f381ed09ea2bcc5868b110c5e06fc0118ac9025e071c49e405583ce00ec56b405183ce00ec0f7812113f1010601d81ef0242079c02089f8808b0d444d081ad13e9010601d81ef0cde079c0f68b1115ae014458782b11536010456480451bee293c011404183ce00ec56b81ed16220dec0288b0f05622a6c1558ab30a5e13dc27a920f004656bc020405183de079c01d8ad703da2c4433781dd035a008c0228ac900a2557cac98afa80a300ec0f38ad703da2c441bd852f0eaa20ec020c6ff0c6600ca01dc05500a207b4020828103de048433781e701aa3be43b187690eae210c01d91e90226511417182ab0062010c12e8c6280ab014402081ef0cde079c06a8e270ed2210c02a8c6128a230ba02ac1ef03ce014402080d51c4e1da4421866f07a627a2028c04100a207b44a1405183da34aa020c1ef024207b40208d911a5629dca2082b106f20d548ff8c091bf61e6c124803105662e540218dc904ba0db43128dc704e61c24027c1cd0045010e8ff879b0ec624b4073404183de19bc1c2812103ce139c27880411a12290c1368f5729ca1d8c69380431a2a05240c495931a51010e68481ef0cde079c13694e51a4e0484521807f009e34a2020c04303920102021c1ef0cde50ac1c2827d0242079c27384f10086014452d8ccd1afa363c0a480950ec62fb477c815704d1014602181ef0cde50ac1c286d502e604840698f57056247a4a728e5f0ec618d431c86a10eae20bc028835707c20acc02a884f142e055c5044055a88a01b2028c1ef024214bc27384f11b8a29d46728c071b4e245c03e8157048e008a021c1ef0cde50ac1c286d502e604842978477008601540698f57056247a472f87630ed618e435087571b9e015c6e28a7519ca301caaf805080af20bc1ab8511102e23f41f0866913b1015613e81ef024207b452d8d8d199a363c07a95b300a305840114043a9ca157c0698d8e808307bc090866f0082010ca2894e501a605b452d404383de19bc23b83850daa010c027818b019e0462027c1ad0046557c0fc8754808705cc0f781210a5e296c5398f57056205d43b580471b9e00c2020c1ef024219bc0208a5b14c2034c15894e5142e09ac539404183de19bca1584f709ea13c4020802302ce335c1cb809c808307bc337942b070a18bc0208031112a1f9c3f48ccc808307bc0238119056205d2019c14b025e04f449e402b9dae1d9c39981b10c66094200dc83b06f614fc37f81b31241005e000942d00c900360ef801a800b0d5400b4001800a0004008866f27a6129c0a040058162013c00283b500c9001600284b7028219ba002c005001a4a4a002c0330122025c0f784a100ca507c7df80030b96001400080410b5217dc9a6948912ba081cb0190111fda0bf4359889d005617143be82c707964a747e28325015e041a020c091012e07bc03280032a621284359800100de12340e987cf0c9611b49a780131fc62274808403380ca507cb0090868003000487b804103be010c87e803321e64aa47e7809121d900ce1da80328087000487b804103be0142020c041214e010c87e90ed0166439a020c04102d63f3a020c04321fa000487b807b0082063a028c20f21d9010e00090f708da000487b83f3006743cc88184b7094a19ba000d0ed036a00047e78019003e00cc22c80430efe0142000c0190342104c019845907ee009410890f309e607b40f3843725ea0004afb910120b6435c22185bf00ba54d49b1821e80670064019845900be09dc27980248067116402f90fd0032104c00f80571f9e04d401980f120b6018488085b5107a4f1402a405788b2017c00c801f21fa165c01283fb1ed6079c03b81a3220616cc2bf815b21ba440435c801320b60634978823a80ab086c86e40419f9e0704020910280a303c482d404187ea0fcc87e8fcf045a0fcc87e86b907ea43b42db8597297a1ff4948804121ba4f1425081d080833f3c35c8054806f) (ReplayFast.packedGroup 6 0x2c42008c0011621000e0098001063a0c5c001893d15920474011400d8d362c42005c01300022c4456b80e5001e084c4fc8afb161e042cad98ac91cea008a004c0130012003c00f4009802600040a281fd15f50016a5a8af2800700040a2814a8003009c0098003000a51048ff879b00420de41aa8dfb01a600c40008905055657f43848023001a07ac1b480110c4a002c8f494e50c6619bc419801504ce307c7a580088023004c001944123fe1e6c01083552bfa0aac158876910862eec5cf8c0904be093a006c0270026000c002944123fe1e6c01080010e12008c1aa83792bfa0aac15889051bf600c43b1882f001a0044415804301c22fda008cc0718c6071c672400d825a00060108003000a0de41aa8dfb0062068400b8001001a00840c8801b00d50036010800306f20d546fd803128821da44218763105e1d5c06981730daa47a4a5a86390c6a0f84030806e8003004c002802100060de41aa8dfb00620ac40698047001a30243f694e500022eec0aa866e801b009c0108003000a0de41aa8dfb0062011c00c82b128821d8c3ab803f006a2fdcaaf82e300a6008a002c0210006003403c803101b200ac3078633000a008400180d90c1e10242a080111a2a0074694953f03d6008c69583851129004601080ab0a2e000c204854102e600e43a891db0652123c2448420801b009c01680210032077c01789050cde028c00880071a2a0034289803916ae521caaf80371796008c0538fe5011250dc01440398026008400187550ebe47fc41c830f21fe34ac0f58d28806f0084a4387e1120e06045e58d29004604443e44005806e37ec1a7803d000900de1b983850e0e34aa017c0130042000c069801929ca34ac0f58d2900ba130468a402d8026007c009800f03fa3452015c0210006034c2a0849308aa0c9c43387cc8043004c072800301a6064452182b1142e0acc504802114ee05dc7668157109d008600980e50006290c1588a17288247fc3cd870900461b64010884f038e0c4a010c01301ca000c521944123fe1e6c48a82ab14ea091451140038006039452d4003800603ea005c943038e339a001cd090026008400183790056040c005402b800600c2010c0270006241468483790062002e00985d512ee0c5c18e8957199a483c01140039a12009c0098003001624141bc8021005a00ac6c789ab00460acc155848b038e2cd2016c0130016000c0108d7d03d636443f688250556333401180a51895008602e8d8f0c4a0192001c00b00060084337896d001e00ae0098d8f1a1233340858d7c804307c40094003802606440018011003d000e009862503d604b40018081156e0084098807101d2364434d869d0cde25b466640218026009c08a801e8007009c09680030041007e0f8866e8017002c00dc0270032006a005cd91008e363c0098047001619bc00f813900da5502013c6b3002705140094025805e1d4200ec51702e21b4ca7487550ebe1e1441c84750f421974020401b8342005c056802c8007000c01c40198076009200bc03b0395004e0158049002604bc1bc80170826039400c854128820ac415591ff0ed2285c47b8175173e1e6c42192e70212093c01b825f0dfe2eec013831100b6301a00bc03101ca005c00cc2b117d9005e05f837905620212009c0e50036004c0968017006211b49238009248e006402a804500d651143aa86fd026500660848229024e19bc29e801d14b6213c069944108b61d9c155859f0046288c0318008802f039400d8013025a00040b4801303be005c367401380760de40b982550286006420981a10472004c52d8a7714ea05dc06994410daa47a472f876323fe18e43cd88db056628240ab884f28561a8c188866f00ae008c49c8a60802700ec0d0823902860de40b9835500d61b542a182ab0026034ca20807d23d2397c3b186350c721d5c41783e100c2318c1598b9302ae3394a1583110cde008c0398ebc8027150c155841306f209544ca8d8f00da312c0258199032e04e40138ccd070e055c160801304c9009e27285bd06aa4dfc3518026803300ec0a18379006200640228355288a0aac0558dfb00d61d54625839501d5011652d8a7714ea017c18994410a2a28243b191ff02ae20bc3cd884f1ef623f4033860f0cba06ac011401980760064018817303ae0424114823904de3de433785050a7a007452d8a612882102423b92ae803b0de41aa94451bf61d543d98ccc803700ec0728af313f205c400d8b1103ae0424337801d161e1b4c28c8045047209bc0d08afb006226fc450404580362c44084866f0452075c07289f915e601140008257230e066c0a6908f04b60352022c22915920dd4018846d0baa049c188814b1d5a008a00ec03b0186050c02c846c803700ec072804513f22bcc027801b161e050c12e810d11ba11b200dcaf30a7e095436f82ab00962acc319801b0046058400e813f15920c54544921b248e11b2027c53f04aa04b40ee8b0f05562acc0258633003a008c00dc01b006700cc564401b86f656bca5a85190daa05c4033831110be1a8c3cd85d50376166c00d401d84922c3c0b08ac9149e37dc337807329c63f9400e80310f4a004c014889b1511012e1bd86ff107e56bc8f18022809303946c6804f1b8e00ac58694410ed2210c1bc92070c6a0f4c63081b70b7a47fc3cd8763105e))) (q (ReplayFast.packedGroup 3 0x1c00780030829003e000800d81ca27e2003c001000e00340ef80e50f3a1d5c018944513f100360008b1100260004002869d0d3619bc4b68ac8800f000456b8001001a19bc0078afb01ca00441bd80150002001c072812313f1001e000800d0cde00441bd800f15f6039400380a7002b27e428980032275001e0038438801b004c000800d000b000456b80170022039400080150c6627e400c879b1076001200cc0130002209c01940158026000400a82b3002e0ac400895b70df620fc3ab8a891536008c07281cd13f2209c1aa8751149e24f45648031161e07dc0264015802a005e1bd8010802b00043cd883b0df6) (q (ReplayFast.packedGroup 2 0x2bcc01880250c1e014409740078002004c002800700122bec87f88370e6a511401840098002004c0038005000600c400494450cde1d5c435879d054500260008af30062102429c801c800f0004587400580260004001800903be084c37c800b161e19bc02e84c115f5000e0008ad700260014008869b0cde) (ReplayFast.packedGroup 0 0xa2800115ae000400680010006001c0f5800506aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37063 : (runProg 6 (evenMask 217) (s37063,get4 s37063 0) p37063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h96 h98 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z6858,(R u1 Z3 1)⟩,⟨Z985,Z5075,Z985,Z985⟩,⟨(R (R Z1868 u98 98) u108 108),Z5496,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u49 Z2688 49),Z6016,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z175 76),Z4196,(R Z7128 u98 98),(R u76 Z175 76)⟩,⟨(R u24 Z1152 24),Z5194,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2122 109),(R (R Z5613 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2986,(R Z6194 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u96 96),(R Z7394 u64 64),(R u1 Z408 1)⟩,⟨Z1380,Z5297,Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R Z5723 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z6440,Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),Z4600,(R Z7724 u92 92),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z5821 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z6658,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,(R Z6948 u92 92),(R u65 Z29 65)⟩,⟨(R u24 Z1002 24),Z5108,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1946,Z5529,Z1946,Z1946⟩,⟨Z2778,(R Z6060 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z4231,(R (R Z7172 u64 64) u123 123),(R u65 Z233 65)⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨Z2189,(R (R Z5643 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3011,Z6242,Z3011,Z3011⟩⟩,⟨⟨Z495,(R (R Z4455 u56 56) u120 120),Z7533,Z495⟩,⟨Z1431,Z5318,Z1431,Z1431⟩,⟨(R u109 Z2360 109),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6526 u92 92) u123 123),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4643 u103 103),(R Z7756 u98 98),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,(R Z6704 u123 123),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7015 u64 64),(R u65 Z62 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5141 u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1980,Z5552,Z1980,Z1980⟩,⟨Z2828,(R Z6098 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z295 u72 72),Z4268,Z7278,(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5239 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2245 44),(R Z5672 u103 103),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3067,(R Z6292 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z536 u12 12),Z4510,(R Z7582 u92 92),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z5768,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3357,(R Z6560 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z894,(R (R Z4680 u56 56) u120 120),(R Z7789 u123 123),Z894⟩,⟨Z1800,(R Z5455 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3675,Z6755,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R Z7085 u98 98),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R (R Z5174 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u8 Z2039 8),(R (R Z5581 u56 56) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2953,Z6148,Z2953,Z2953⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4322,(R Z7345 u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,(R Z5277 u103 103),Z1343,Z1343⟩,⟨(R u45 Z2304 45),Z5699,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3180 u64 64),(R Z6396 u123 123),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z558,(R Z4550 u96 96),(R Z7625 u123 123),Z558⟩,⟨(R u29 Z1509 29),(R Z5374 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),(R Z5794 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3460,(R Z6600 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z932,(R (R Z4712 u56 56) u120 120),(R Z7844 u123 123),Z932⟩,⟨Z1828,(R (R Z5477 u56 56) u120 120),Z1828,Z1828⟩,⟨(R Z2653 u56 56),Z5976,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3756,(R Z6816 u123 123),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R Z6872 u123 123),(R u1 Z15 1)⟩,⟨(R u24 Z990 24),(R (R Z5084 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z1873 45),(R (R Z5505 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),(R Z6024 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z183,(R Z4210 u96 96),Z7137,Z183⟩,⟨Z1161,(R (R Z5204 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u44 Z2140 44),(R (R Z5621 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2990,Z6202,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4391 u103 103),Z7493,(R u65 Z446 65)⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5303 u56 56) u120 120),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3260 u123 123),(R (R Z6494 u92 92) u98 98),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4608 u56 56) u120 120),(R Z7733 u98 98),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z5405,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z6672 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R Z6982 u92 92) u98 98),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),Z5122,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1953,(R (R Z5534 u96 96) u103 103),Z1953,Z1953⟩,⟨(R Z2782 u120 120),Z6068,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4239 u56 56) u120 120),(R Z7204 u92 92),(R u8 Z261 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5225,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u44 Z2199 44),(R (R Z5649 u56 56) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3018,(R Z6254 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4476,Z7540,(R u76 Z499 76)⟩,⟨(R u29 Z1472 29),Z5324,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,(R Z6535 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4651,(R (R Z7761 u98 98) u123 123),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1730,Z5434,Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,(R Z6721 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,Z7039,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5147 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1989,(R Z5561 u103 103),Z1989,Z1989⟩,⟨(R (R Z2836 u103 103) u120 120),Z6114,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4288,Z7307,(R Z299 u72 72)⟩,⟨Z1311,(R (R Z5254 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u44 Z2253 44),Z5679,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3099 u108 108) u123 123),(R Z6362 u98 98),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4523 u96 96) u103 103),(R Z7589 u98 98),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z5354,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z5773,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3413,(R (R Z6568 u64 64) u98 98),Z3413,Z3413⟩⟩,⟨⟨Z907,Z4692,Z7805,Z907⟩,⟨(R Z1813 u103 103),(R Z5459 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3682,(R Z6769 u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,Z7091,(R u65 Z117 65)⟩,⟨Z1127,(R (R Z5179 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2067,Z5592,Z2067,Z2067⟩,⟨Z2963,Z6160,Z2963,Z2963⟩⟩,⟨⟨(R u8 Z354 8),Z4336,(R Z7354 u98 98),(R u8 Z354 8)⟩,⟨Z1353,Z5282,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R Z5709 u96 96) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,(R Z6410 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4566,(R (R Z7692 u92 92) u98 98),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z5800,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z6612,Z3465,Z3465⟩⟩,⟨⟨Z957,(R (R Z4718 u56 56) u120 120),Z957,Z957⟩,⟨(R u44 Z1833 44),(R Z5481 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2664,(R Z5988 u92 92),Z2664,Z2664⟩,⟨Z3763,(R Z6831 u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R (R Z6883 u64 64) u123 123),(R u65 Z21 65)⟩,⟨(R u24 Z994 24),Z5090,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1920 u103 103),Z5514,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,Z6034,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z195 1),Z4218,Z7146,(R u1 Z195 1)⟩,⟨Z1192,Z5209,Z1192,Z1192⟩,⟨(R u44 Z2152 44),(R Z5629 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2995,Z6214,Z2995,Z2995⟩⟩,⟨⟨Z459,(R (R Z4407 u56 56) u120 120),(R Z7514 u92 92),Z459⟩,⟨Z1414,(R (R Z5309 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R Z5732 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3293,(R Z6502 u92 92),Z3293,Z3293⟩⟩,⟨⟨Z724,(R Z4628 u103 103),(R (R Z7739 u98 98) u123 123),Z724⟩,⟨(R u93 Z1595 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2522,Z2522⟩,⟨Z3585,Z6680,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z6992 u98 98),(R u1 Z38 1)⟩,⟨Z1018,Z5133,Z1018,Z1018⟩,⟨Z1966,(R Z5539 u96 96),Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z6080,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z281,Z4247,Z7221,Z281⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5230,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z5658 u96 96),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3024,Z6262,Z3024,Z3024⟩⟩,⟨⟨Z503,Z4491,(R Z7555 u123 123),Z503⟩,⟨(R u93 Z1485 93),(R Z5329 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z5752 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,(R Z6539 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4659 u56 56) u120 120),Z7771,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z5439 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,Z6732,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4131,Z7055,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),Z5156,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1999,(R (R Z5568 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2893,(R Z6127 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4297 u56 56) u120 120),Z7312,(R u8 Z308 8)⟩,⟨Z1323,(R Z5261 u96 96),Z1323,Z1323⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5685 u103 103),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6371,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4536 u96 96),Z7599,(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5360,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2433 u103 103),(R (R Z5779 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3427,Z6580,Z3427,Z3427⟩⟩,⟨⟨Z922,Z4700,(R Z7810 u123 123),Z922⟩,⟨Z1818,(R Z5463 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z5954,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3726,Z6793,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4174 u56 56) u120 120),(R Z7105 u123 123),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z5186,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5600 u96 96) u103 103),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2973,Z6170,Z2973,Z2973⟩⟩,⟨⟨(R u8 Z360 8),Z4341,Z7364,(R u8 Z360 8)⟩,⟨(R Z1357 u92 92),(R Z5287 u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3206,Z6418,Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4575 u56 56) u120 120),(R Z7700 u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u96 96),Z5383,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2505 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z6620,Z3491,Z3491⟩⟩,⟨⟨Z967,Z4728,Z967,Z967⟩,⟨(R u44 Z1838 44),(R Z5486 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2674,Z5996,Z2674,Z2674⟩,⟨Z3769,(R Z6840 u98 98),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3850,Z6893,(R u65 Z25 65)⟩,⟨Z998,Z5099,Z998,Z998⟩,⟨Z1937,(R Z5524 u103 103),Z1937,Z1937⟩,⟨Z2768,Z6048,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4226,(R Z7161 u123 123),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z5634 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3000,Z6224,Z3000,Z3000⟩⟩,⟨⟨(R Z483 u12 12),Z4448,(R Z7525 u98 98),(R Z483 u12 12)⟩,⟨Z1422,Z5314,Z1422,Z1422⟩,⟨(R u45 Z2339 45),(R Z5736 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6514 u92 92),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z7744 u98 98),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5420 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z5839 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R Z6684 u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7010,(R u1 Z42 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5137,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1973 u98 98),Z5545,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2804,Z6088,Z2804,Z2804⟩⟩,⟨⟨Z291,Z4252,(R (R Z7256 u64 64) u98 98),Z291⟩,⟨(R u93 Z1281 93),Z5234,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5666,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u44 Z3060 44),Z6280,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z512,(R (R Z4499 u56 56) u120 120),(R (R Z7566 u64 64) u123 123),Z512⟩,⟨(R u93 Z1489 93),Z5338,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R Z5761 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3341,(R Z6550 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4668,(R Z7775 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1786,Z5447,Z1786,Z1786⟩,⟨(R u49 Z2578 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,Z6739,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4144,(R Z7066 u123 123),(R u1 Z99 1)⟩,⟨(R u24 Z1098 24),Z5163,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2030,(R (R Z5573 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z6134,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z340,Z4308,(R Z7321 u92 92),Z340⟩,⟨Z1330,(R Z5265 u96 96),Z1330,Z1330⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5690,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6384,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z551,(R (R (R Z4540 u56 56) u96 96) u120 120),Z7608,Z551⟩,⟨(R u29 Z1505 29),(R Z5370 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z5787,Z2469,Z2469⟩,⟨Z3454,Z6588,Z3454,Z3454⟩⟩,⟨⟨Z926,Z4708,(R (R Z7817 u64 64) u123 123),Z926⟩,⟨Z1822,(R (R Z5469 u56 56) u120 120),Z1822,Z1822⟩,⟨(R Z2649 u56 56),Z5962,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3733,(R Z6807 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,Z4184,(R Z7122 u92 92),Z139⟩,⟨Z1146,Z5190,Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R Z5605 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,Z6182,Z2979,Z2979⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4354 u56 56) u120 120),Z7383,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1368,Z5292,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R (R Z5717 u96 96) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z6430,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4588,(R Z7707 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5388,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z5815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z6627 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z971,(R (R Z5069 u56 56) u120 120),Z971,Z971⟩,⟨Z1863,Z5491,Z1863,Z1863⟩,⟨Z2678,Z6008,Z2678,Z2678⟩,⟨Z3794,Z6848,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R Z6861 u123 123),(R u1 Z5 1)⟩,⟨Z986,(R Z5077 u96 96),Z986,Z986⟩,⟨(R Z1869 u108 108),(R (R Z5499 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2693 49),Z6018,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z176 76),Z4197,(R Z7129 u98 98),(R u76 Z176 76)⟩,⟨(R u24 Z1154 24),Z5196,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2128 109),Z5615,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2987,(R Z6196 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z434 65),(R Z4379 u96 96),(R (R Z7397 u64 64) u123 123),(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5299 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2328 109),(R Z5724 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,(R Z6442 u123 123),Z3246,Z3246⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4605 u56 56) u120 120),(R (R Z7725 u92 92) u123 123),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z5401,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z5822 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3519,Z6660,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3856,Z6950,(R u65 Z30 65)⟩,⟨Z1003,(R (R Z5111 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1947,Z5531,Z1947,Z1947⟩,⟨Z2779,(R Z6062 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),Z4232,Z7174,(R u65 Z239 65)⟩,⟨(R u24 Z1203 24),Z5222,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2192 44),Z5644,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3012,Z6244,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4456 u56 56) u120 120),Z7534,(R u76 Z496 76)⟩,⟨(R Z1437 u12 12),(R Z5319 u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2361 109),(R Z5744 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R (R Z6528 u92 92) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z767,(R Z4644 u103 103),(R (R Z7757 u98 98) u123 123),Z767⟩,⟨Z1723,Z5430,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z5844,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,(R Z6708 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7029 u123 123),(R u65 Z63 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5144 u56 56) u96 96) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1983,(R (R Z5555 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2831,Z6102,Z2831,Z2831⟩⟩,⟨⟨(R Z296 u72 72),(R Z4272 u96 96),Z7280,(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2247 44),Z5673,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3068 44),Z6350,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z538,Z4512,(R (R Z7586 u92 92) u123 123),Z538⟩,⟨(R u93 Z1494 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,(R (R Z6564 u98 98) u123 123),Z3359,Z3359⟩⟩,⟨⟨Z904,Z4683,(R (R Z7796 u64 64) u123 123),Z904⟩,⟨Z1801,(R (R Z5456 u96 96) u103 103),Z1801,Z1801⟩,⟨(R u49 Z2589 49),Z5866,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3677,Z6758,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,Z7086,(R u1 Z104 1)⟩,⟨(R u24 Z1109 24),Z5175,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u8 Z2043 8),(R (R Z5582 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2958,Z6150,Z2958,Z2958⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4326 u96 96),(R Z7347 u92 92),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,Z5278,Z1350,Z1350⟩,⟨(R u45 Z2305 45),(R (R Z5702 u56 56) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3181 u64 64),(R Z6400 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z564,(R Z4551 u96 96),(R (R Z7688 u92 92) u98 98),Z564⟩,⟨(R u29 Z1510 29),Z5375,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2477 80),(R Z5795 u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3462,Z6606,Z3462,Z3462⟩⟩,⟨⟨Z933,(R (R Z4714 u56 56) u120 120),(R Z7846 u123 123),Z933⟩,⟨(R u44 Z1829 44),Z5478,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2654 u56 56),Z5978,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3758,(R Z6817 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R Z6873 u64 64),(R u1 Z18 1)⟩,⟨Z991,Z5085,Z991,Z991⟩,⟨Z1894,Z5507,Z1894,Z1894⟩,⟨(R u113 Z2720 113),(R Z6026 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4214,Z7139,(R u76 Z187 76)⟩,⟨Z1167,Z5205,Z1167,Z1167⟩,⟨Z2145,Z5624,Z2145,Z2145⟩,⟨Z2991,Z6204,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),(R Z4392 u103 103),Z7495,(R u65 Z447 65)⟩,⟨(R (R Z1410 u92 92) u123 123),Z5306,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2332 45),(R (R Z5729 u96 96) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3261,(R (R Z6496 u92 92) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z712 80),(R Z4622 u103 103),(R Z7735 u98 98),(R u80 Z712 80)⟩,⟨(R u93 Z1592 93),Z5407,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),(R Z5831 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z6674,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z6984 u92 92),Z35⟩,⟨(R u24 Z1007 24),(R (R Z5123 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1954,(R Z5535 u96 96),Z1954,Z1954⟩,⟨(R Z2783 u120 120),Z6070,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4240 u56 56) u120 120),Z7206,(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5226,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨Z3021,(R Z6256 u98 98),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z500 76),(R Z4482 u103 103),Z7542,(R u76 Z500 76)⟩,⟨(R u29 Z1476 29),Z5325,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3323,(R Z6536 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4652,(R (R Z7765 u64 64) u98 98),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1733,(R Z5435 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z5850,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z6722,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R Z7042 u92 92),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z5150,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1993,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1993,Z1993⟩,⟨(R (R Z2837 u103 103) u120 120),Z6118,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4289,(R Z7309 u92 92),Z300⟩,⟨Z1317,Z5255,Z1317,Z1317⟩,⟨(R u44 Z2254 44),(R Z5680 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z6364 u98 98),(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4526 u96 96),(R Z7591 u98 98),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),Z5356,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R (R Z5775 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3417,Z6570,Z3417,Z3417⟩⟩,⟨⟨Z908,(R (R Z4694 u56 56) u120 120),(R Z7807 u64 64),Z908⟩,⟨(R Z1814 u103 103),(R (R (R Z5460 u56 56) u96 96) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z5872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3684,Z6771,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R Z7093 u123 123),(R u65 Z118 65)⟩,⟨Z1131,Z5180,Z1131,Z1131⟩,⟨(R (R Z2078 u72 72) u103 103),Z5593,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2964,(R Z6164 u123 123),Z2964,Z2964⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4338 u103 103),(R Z7356 u98 98),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1354 u92 92),Z5283,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),(R Z5710 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,(R Z6412 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4568,(R (R (R Z7696 u64 64) u92 92) u98 98),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1534 93),Z5380,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z5801,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3467,Z6614,Z3467,Z3467⟩⟩,⟨⟨Z958,(R (R Z4719 u56 56) u120 120),Z958,Z958⟩,⟨Z1834,(R Z5483 u103 103),Z1834,Z1834⟩,⟨Z2668,(R Z5990 u98 98),Z2668,Z2668⟩,⟨Z3764,(R Z6833 u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,Z6887,(R u65 Z22 65)⟩,⟨(R u24 Z995 24),Z5093,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨Z2754,Z6036,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z200 1),(R Z4222 u103 103),Z7148,(R u1 Z200 1)⟩,⟨Z1193,(R Z5211 u96 96),Z1193,Z1193⟩,⟨Z2156,(R Z5630 u103 103),Z2156,Z2156⟩,⟨Z2996,Z6216,Z2996,Z2996⟩⟩,⟨⟨Z465,(R (R Z4408 u56 56) u120 120),(R Z7516 u92 92),Z465⟩,⟨Z1417,Z5310,Z1417,Z1417⟩,⟨(R u45 Z2336 45),(R Z5733 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3296,(R Z6504 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R Z745 u16 16),(R Z4632 u103 103),(R (R Z7740 u64 64) u98 98),(R Z745 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5413 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5835 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3586,(R Z6681 u123 123),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z6993 u98 98),(R u1 Z39 1)⟩,⟨Z1019,(R (R Z5134 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1970,(R Z5540 u96 96),Z1970,Z1970⟩,⟨Z2787,Z6082,Z2787,Z2787⟩⟩,⟨⟨Z282,Z4248,(R Z7240 u92 92),Z282⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5231 u56 56) u120 120),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2237 u108 108),(R (R (R Z5659 u56 56) u96 96) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3052,Z6272,Z3052,Z3052⟩⟩,⟨⟨Z504,Z4492,(R Z7556 u64 64),Z504⟩,⟨(R u93 Z1486 93),Z5330,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z5755,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,(R Z6540 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4660 u56 56) u120 120),Z7772,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5441,Z1737,Z1737⟩,⟨Z2575,Z5854,Z2575,Z2575⟩,⟨Z3645,Z6735,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R Z7057 u92 92),(R u1 Z90 1)⟩,⟨Z1091,Z5158,Z1091,Z1091⟩,⟨Z2000,Z5569,Z2000,Z2000⟩,⟨(R u49 Z2895 49),(R Z6128 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4298 u56 56) u120 120),Z7314,(R u8 Z309 8)⟩,⟨Z1327,(R Z5262 u96 96),Z1327,Z1327⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5686 u103 103),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6378,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4537 u56 56) u96 96) u120 120),(R Z7604 u64 64),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5362,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z5783 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3430,Z6582,Z3430,Z3430⟩⟩,⟨⟨Z923,Z4702,(R Z7814 u64 64),Z923⟩,⟨Z1819,Z5464,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z5956,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3729,(R Z6795 u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4175 u56 56) u120 120),(R (R Z7118 u92 92) u98 98),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R (R Z5187 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5601 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2975,Z6172,Z2975,Z2975⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4342,(R Z7369 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1358,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z5714 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3207,Z6420,Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4576 u56 56) u120 120),(R (R Z7703 u92 92) u123 123),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5384,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z5812 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,(R Z6622 u123 123),Z3493,Z3493⟩⟩,⟨⟨Z968,Z4732,Z968,Z968⟩,⟨Z1850,(R Z5487 u103 103),Z1850,Z1850⟩,⟨(R Z2675 u120 120),Z5998,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3771,(R Z6842 u98 98),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R Z6900 u64 64),(R u65 Z26 65)⟩,⟨Z999,Z5101,Z999,Z999⟩,⟨Z1940,Z5526,Z1940,Z1940⟩,⟨Z2769,Z6050,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4227,(R Z7165 u123 123),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R Z5218 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5636,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3005,(R Z6228 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z486 76),Z4452,(R Z7526 u98 98),(R u76 Z486 76)⟩,⟨Z1424,Z5315,Z1424,Z1424⟩,⟨(R u109 Z2356 109),(R Z5737 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3313 u96 96),(R Z6516 u92 92),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z7745 u98 98),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z5840,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R Z6688 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7011,(R u1 Z43 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5138 u96 96),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1974,(R (R Z5547 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2805,Z6090,Z2805,Z2805⟩⟩,⟨⟨Z292,Z4254,(R Z7264 u64 64),Z292⟩,⟨(R u93 Z1286 93),Z5235,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2241 u123 123),(R (R Z5668 u56 56) u120 120),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3061,Z6284,Z3061,Z3061⟩⟩,⟨⟨Z531,(R (R Z4500 u56 56) u120 120),(R (R Z7578 u92 92) u98 98),Z531⟩,⟨(R u93 Z1490 93),Z5340,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z5762 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,(R Z6552 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R Z7785 u123 123),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,(R (R Z5450 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2579 49),Z5861,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3668,Z6740,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4146 u96 96),(R Z7067 u64 64),(R u1 Z100 1)⟩,⟨Z1102,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1102,Z1102⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨(R Z2942 u123 123),Z6136,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z343,Z4312,Z7326,Z343⟩,⟨Z1332,(R Z5267 u96 96),Z1332,Z1332⟩,⟨(R u45 Z2297 45),Z5691,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6386,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z554,(R Z4543 u96 96),(R Z7611 u64 64),Z554⟩,⟨(R u29 Z1506 29),(R Z5371 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2470 80),(R Z5789 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3455,Z6592,Z3455,Z3455⟩⟩,⟨⟨Z927,(R (R Z4709 u56 56) u120 120),(R Z7835 u123 123),Z927⟩,⟨(R u44 Z1823 44),Z5470,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2650 u56 56),Z5964,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3735,(R Z6808 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4188,(R Z7125 u92 92),Z141⟩,⟨(R Z1147 u88 88),Z5191,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5606 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2983,Z6184,Z2983,Z2983⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4356 u56 56) u120 120),(R Z7386 u123 123),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1369,(R (R Z5294 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R Z5718 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3233 u64 64),Z6432,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4591 u103 103),(R Z7709 u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z5816,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z6628 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z979,Z5070,Z979,Z979⟩,⟨(R (R Z1865 u98 98) u108 108),Z5492,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2679 u120 120),Z6010,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3795,Z6850,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R Z6862 u64 64),(R u1 Z6 1)⟩,⟨Z988,Z5079,Z988,Z988⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5503 u56 56) u120 120),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u113 Z2708 113),Z6020,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4206,(R Z7131 u98 98),(R u76 Z181 76)⟩,⟨(R u24 Z1155 24),(R Z5197 u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2133,(R Z5617 u103 103),Z2133,Z2133⟩,⟨Z2988,Z6198,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z440 65),Z4384,(R Z7490 u92 92),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),Z5300,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2329,(R (R Z5725 u96 96) u103 103),Z2329,Z2329⟩,⟨(R Z3258 u123 123),(R Z6444 u123 123),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4606 u56 56) u120 120),(R (R Z7731 u64 64) u92 92),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z5402,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,Z6664,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3857,Z6951,(R u65 Z31 65)⟩,⟨Z1004,Z5113,Z1004,Z1004⟩,⟨Z1948,(R Z5532 u96 96),Z1948,Z1948⟩,⟨Z2780,(R Z6064 u98 98),Z2780,Z2780⟩⟩,⟨⟨Z244,Z4236,Z7182,Z244⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5223,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u44 Z2197 44),(R (R Z5647 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3016,(R Z6250 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z497 76),(R Z4470 u96 96),(R Z7537 u123 123),(R u76 Z497 76)⟩,⟨(R Z1438 u12 12),Z5320,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2362 109),(R Z5746 u96 96),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,(R (R Z6532 u64 64) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z776,(R Z4647 u103 103),(R (R Z7758 u64 64) u98 98),Z776⟩,⟨Z1725,(R Z5432 u96 96),Z1725,Z1725⟩,⟨(R u49 Z2532 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R (R Z6712 u64 64) u123 123),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R Z7035 u64 64),(R u65 Z64 65)⟩,⟨Z1042,(R Z5145 u96 96),Z1042,Z1042⟩,⟨Z1984,(R Z5559 u103 103),Z1984,Z1984⟩,⟨(R (R Z2834 u103 103) u120 120),Z6106,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4276,(R Z7281 u123 123),(R Z297 u72 72)⟩,⟨Z1304,Z5244,Z1304,Z1304⟩,⟨(R u44 Z2248 44),(R (R Z5676 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3072 44),(R Z6358 u92 92),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4518 u96 96),(R (R Z7587 u64 64) u92 92),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),(R Z5352 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z5771,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,(R (R Z6566 u64 64) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z905,Z4684,Z7803,Z905⟩,⟨Z1811,(R Z5457 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3679,(R Z6763 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4158 u103 103),Z7087,(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),Z5176,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u8 Z2045 8),(R (R Z5583 u56 56) u120 120),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2959,Z6154,Z2959,Z2959⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4332,(R (R Z7351 u92 92) u123 123),(R (R Z351 u72 72) u103 103)⟩,⟨Z1351,Z5280,Z1351,Z1351⟩,⟨(R u45 Z2312 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z6406 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4559 u103 103),(R (R Z7689 u92 92) u98 98),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2481 80),(R (R Z5798 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3463,Z6608,Z3463,Z3463⟩⟩,⟨⟨Z934,(R (R Z4715 u56 56) u120 120),(R (R Z7848 u64 64) u123 123),Z934⟩,⟨Z1830,Z5479,Z1830,Z1830⟩,⟨Z2662,Z5980,Z2662,Z2662⟩,⟨Z3759,(R (R Z6829 u92 92) u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z6876 u123 123),(R u65 Z19 65)⟩,⟨Z992,Z5086,Z992,Z992⟩,⟨(R u109 Z1905 109),Z5508,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z6028 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z190 u72 72),Z4215,(R Z7143 u123 123),(R Z190 u72 72)⟩,⟨Z1186,Z5207,Z1186,Z1186⟩,⟨(R u44 Z2150 44),(R Z5625 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2993,Z6210,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z452 65),Z4398,(R (R Z7512 u92 92) u98 98),(R u65 Z452 65)⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R Z5307 u56 56) u120 120),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 Z2333 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3263 u123 123),(R Z6498 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z715,(R Z4623 u103 103),(R Z7736 u98 98),Z715⟩,⟨(R u93 Z1593 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3581,Z6676,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z6986 u92 92),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),(R Z5127 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1960,(R Z5537 u96 96),Z1960,Z1960⟩,⟨(R Z2784 u120 120),Z6072,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4243,Z7207,(R u8 Z263 8)⟩,⟨(R u24 Z1212 24),(R Z5227 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2205,(R Z5654 u96 96),Z2205,Z2205⟩,⟨Z3022,Z6258,Z3022,Z3022⟩⟩,⟨⟨(R u76 Z501 76),Z4486,(R Z7544 u123 123),(R u76 Z501 76)⟩,⟨(R u29 Z1483 29),Z5326,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2381,(R Z5750 u96 96),Z2381,Z2381⟩,⟨Z3324,(R Z6537 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4656,(R (R Z7767 u64 64) u98 98),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1734,Z5436,Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z5851,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,Z6723,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4128,Z7045,(R Z87 u98 98)⟩,⟨(R u93 Z1077 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1994,(R Z5563 u103 103),Z1994,Z1994⟩,⟨(R (R Z2838 u103 103) u120 120),Z6120,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4292,(R Z7310 u98 98),(R u8 Z302 8)⟩,⟨Z1321,(R Z5259 u96 96),Z1321,Z1321⟩,⟨(R u44 Z2256 44),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u123 123),Z6366,(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4527 u96 96),(R (R Z7596 u64 64) u98 98),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z5357,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z5776,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨Z920,(R (R Z4695 u56 56) u120 120),Z7808,Z920⟩,⟨Z1815,(R Z5461 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z5883,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3688,Z6773,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4168,(R Z7096 u92 92),(R u65 Z125 65)⟩,⟨Z1138,(R (R Z5183 u56 56) u120 120),Z1138,Z1138⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5594 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,(R Z6166 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u8 Z357 8),(R Z4339 u103 103),(R (R Z7361 u64 64) u98 98),(R u8 Z357 8)⟩,⟨(R Z1355 u92 92),Z5284,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5711 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,Z6414,Z3199,Z3199⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4572,(R Z7697 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1535 93),Z5381,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,Z6616,Z3488,Z3488⟩⟩,⟨⟨Z959,(R (R Z4720 u56 56) u120 120),Z959,Z959⟩,⟨(R u44 Z1835 44),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,(R Z5992 u98 98),Z2669,Z2669⟩,⟨Z3765,(R (R Z6838 u64 64) u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z6890 u92 92),(R u65 Z23 65)⟩,⟨(R u24 Z996 24),Z5095,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1931,(R (R Z5517 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2756 u56 56),Z6038,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4223 u103 103),(R Z7150 u123 123),(R u1 Z207 1)⟩,⟨Z1194,(R Z5214 u103 103),Z1194,Z1194⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5631 u103 103),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2997,Z6218,Z2997,Z2997⟩⟩,⟨⟨Z478,Z4420,(R Z7522 u98 98),Z478⟩,⟨Z1418,Z5311,Z1418,Z1418⟩,⟨(R u45 Z2337 45),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3302,(R Z6510 u92 92),Z3302,Z3302⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4633 u56 56) u103 103) u120 120),(R Z7742 u98 98),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5414 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5836 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R Z6682 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z6995 u98 98),(R u1 Z40 1)⟩,⟨Z1025,Z5135,Z1025,Z1025⟩,⟨(R Z1971 u98 98),(R Z5541 u96 96),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2801,Z6084,Z2801,Z2801⟩⟩,⟨⟨Z283,Z4250,(R Z7249 u98 98),Z283⟩,⟨Z1254,Z5232,Z1254,Z1254⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5660 u96 96),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u44 Z3055 44),Z6274,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z505,Z4496,(R Z7559 u123 123),Z505⟩,⟨(R u93 Z1487 93),(R Z5332 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R (R Z5757 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,(R Z6546 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4663,Z7773,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R (R Z5857 u56 56) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3647,(R Z6737 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,Z7059,(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5161 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2001,Z5570,Z2001,Z2001⟩,⟨(R u113 Z2927 113),(R Z6130 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4299 u56 56) u120 120),(R Z7318 u123 123),(R u8 Z310 8)⟩,⟨Z1328,(R Z5263 u96 96),Z1328,Z1328⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5688,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6380,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4538 u56 56) u96 96) u120 120),Z7606,(R u76 Z548 76)⟩,⟨(R u29 Z1503 29),(R Z5368 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2446 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩,⟨⟨Z924,Z4704,(R Z7815 u123 123),Z924⟩,⟨(R u44 Z1820 44),Z5466,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,Z5958,Z2628,Z2628⟩,⟨Z3730,Z6798,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4176 u56 56) u120 120),(R Z7119 u92 92),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R (R Z5188 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,(R Z5603 u96 96),Z2083,Z2083⟩,⟨Z2976,Z6178,Z2976,Z2976⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4343,(R Z7375 u123 123),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1359 u92 92),(R Z5289 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5715 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3208,Z6426,Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4580,(R (R Z7704 u64 64) u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z5813 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z6624 u123 123),Z3495,Z3495⟩⟩,⟨⟨Z969,Z5060,Z969,Z969⟩,⟨Z1851,Z5488,Z1851,Z1851⟩,⟨(R Z2676 u120 120),Z6000,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3774,(R (R Z6846 u98 98) u123 123),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3853,(R Z6906 u92 92),(R u65 Z27 65)⟩,⟨(R u24 Z1000 24),(R Z5104 u96 96),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1941,Z5527,Z1941,Z1941⟩,⟨Z2770,Z6052,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4228,(R Z7170 u123 123),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5219,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2187 u98 98),Z5637,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3006,Z6238,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4453 u56 56) u120 120),(R (R Z7530 u64 64) u98 98),(R u76 Z488 76)⟩,⟨Z1426,(R Z5316 u96 96),Z1426,Z1426⟩,⟨(R u109 Z2357 109),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6520 u92 92),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4639 u103 103),(R (R Z7746 u98 98) u123 123),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z5841,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z6692,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7013,(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z5139 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1975 u98 98),Z5549,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2807,Z6092,Z2807,Z2807⟩⟩,⟨⟨Z293,Z4258,Z7266,Z293⟩,⟨(R u93 Z1287 93),(R Z5236 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2243 44),Z5669,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3062 44),(R Z6286 u123 123),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z532,Z4504,(R Z7579 u92 92),Z532⟩,⟨(R u93 Z1491 93),Z5342,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3352,(R Z6554 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4677 u56 56) u120 120),(R Z7786 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5451,Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R (R Z5863 u56 56) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3671,Z6742,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4147 u96 96),Z7082,(R u1 Z101 1)⟩,⟨Z1105,(R Z5169 u103 103),Z1105,Z1105⟩,⟨(R u8 Z2034 8),(R (R Z5577 u56 56) u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2946,Z6138,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u72 72),Z4314,(R Z7331 u64 64),(R Z347 u72 72)⟩,⟨Z1341,(R (R Z5273 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6388,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z555,(R Z4547 u96 96),(R Z7621 u123 123),Z555⟩,⟨(R u29 Z1507 29),(R Z5372 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3456,(R Z6596 u123 123),Z3456,Z3456⟩⟩,⟨⟨Z929,(R (R Z4710 u56 56) u120 120),(R Z7841 u64 64),Z929⟩,⟨(R u44 Z1826 44),(R Z5473 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2651 u56 56),Z5966,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3738,Z6809,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4190,(R (R Z7126 u92 92) u123 123),(R u8 Z160 8)⟩,⟨Z1148,Z5192,Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z5607 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2984,(R Z6190 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4374,(R Z7387 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨Z1370,Z5295,Z1370,Z1370⟩,⟨(R u109 Z2324 109),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),Z6434,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z671,Z4595,(R (R Z7711 u64 64) u92 92),Z671⟩,⟨(R u29 Z1565 29),(R Z5396 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,Z6654,Z3503,Z3503⟩⟩,⟨⟨Z980,Z5071,Z980,Z980⟩,⟨(R (R Z1866 u98 98) u108 108),Z5493,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2680 u120 120),Z6012,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3797,(R Z6855 u64 64),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,Z6871,(R u1 Z9 1)⟩,⟨Z989,Z5081,Z989,Z989⟩,⟨Z1871,(R (R Z5504 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z6022 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4208,(R (R Z7136 u64 64) u98 98),(R u76 Z182 76)⟩,⟨(R u24 Z1158 24),Z5201,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2136,Z5618,Z2136,Z2136⟩,⟨Z2989,Z6200,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4388,Z7492,(R u65 Z441 65)⟩,⟨(R (R Z1408 u92 92) u123 123),Z5302,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2330 45),(R (R Z5727 u96 96) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3259 u123 123),(R Z6448 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z696,(R (R Z4607 u56 56) u120 120),(R (R (R Z7732 u64 64) u92 92) u123 123),Z696⟩,⟨(R u93 Z1590 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z5827 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z6668 u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z6953,(R u65 Z32 65)⟩,⟨Z1005,(R Z5116 u96 96),Z1005,Z1005⟩,⟨Z1950,(R Z5533 u96 96),Z1950,Z1950⟩,⟨(R Z2781 u120 120),Z6066,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4238 u56 56) u120 120),(R Z7187 u64 64),Z247⟩,⟨(R u24 Z1206 24),(R Z5224 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2198 44),(R (R Z5648 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3017,(R Z6252 u92 92),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z498 76),Z4474,(R Z7538 u64 64),(R u76 Z498 76)⟩,⟨(R u29 Z1468 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,(R Z6534 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4650,(R Z7760 u98 98),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1729,Z5433,Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,Z6713,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4122,(R (R Z7036 u64 64) u123 123),(R u65 Z66 65)⟩,⟨Z1065,(R Z5146 u96 96),Z1065,Z1065⟩,⟨Z1987,(R Z5560 u103 103),Z1987,Z1987⟩,⟨(R Z2835 u120 120),Z6108,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z298,Z4280,(R Z7285 u123 123),Z298⟩,⟨Z1307,(R Z5247 u96 96),Z1307,Z1307⟩,⟨(R u44 Z2250 44),Z5678,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3089,(R Z6360 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4522 u96 96) u103 103),(R Z7588 u98 98),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5353,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z5772,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3395,(R (R Z6567 u64 64) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z906,Z4688,Z7804,Z906⟩,⟨(R Z1812 u103 103),(R Z5458 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3680,Z6766,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4159 u103 103),Z7089,(R u65 Z116 65)⟩,⟨Z1114,Z5177,Z1114,Z1114⟩,⟨(R u8 Z2048 8),(R Z5590 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2962,Z6156,Z2962,Z2962⟩⟩,⟨⟨(R Z352 u103 103),Z4334,(R (R Z7352 u64 64) u92 92),(R Z352 u103 103)⟩,⟨Z1352,(R (R Z5281 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R Z6408 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z593 76),Z4564,(R (R Z7691 u92 92) u98 98),(R u76 Z593 76)⟩,⟨(R u93 Z1532 93),Z5377,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u108 108),Z5799,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3464,Z6610,Z3464,Z3464⟩⟩,⟨⟨Z936,(R (R Z4716 u56 56) u120 120),(R (R Z7852 u64 64) u123 123),Z936⟩,⟨(R u44 Z1832 44),Z5480,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2663,(R Z5986 u92 92),Z2663,Z2663⟩,⟨Z3762,(R Z6830 u92 92),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R Z6882 u64 64),(R u65 Z20 65)⟩,⟨Z993,Z5089,Z993,Z993⟩,⟨(R u109 Z1906 109),(R Z5513 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6030,Z2734,Z2734⟩⟩,⟨⟨Z194,Z4216,(R Z7144 u64 64),Z194⟩,⟨Z1190,Z5208,Z1190,Z1190⟩,⟨(R u44 Z2151 44),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2994,Z6212,Z2994,Z2994⟩⟩,⟨⟨Z455,(R (R Z4406 u56 56) u120 120),(R Z7513 u92 92),Z455⟩,⟨(R Z1412 u123 123),(R (R Z5308 u56 56) u120 120),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2334 45),(R (R Z5731 u96 96) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3291,(R Z6500 u92 92),Z3291,Z3291⟩⟩,⟨⟨Z722,(R Z4627 u103 103),(R Z7738 u98 98),Z722⟩,⟨(R u93 Z1594 93),Z5409,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3582,Z6678,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z6987 u92 92),(R u1 Z37 1)⟩,⟨Z1009,Z5131,Z1009,Z1009⟩,⟨Z1965,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1965,Z1965⟩,⟨Z2785,Z6078,Z2785,Z2785⟩⟩,⟨⟨Z267,Z4244,Z7209,Z267⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5228,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2209,(R Z5656 u96 96),Z2209,Z2209⟩,⟨Z3023,Z6260,Z3023,Z3023⟩⟩,⟨⟨Z502,Z4487,Z7552,Z502⟩,⟨(R u93 Z1484 93),Z5328,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z5751 u96 96),Z2382,Z2382⟩,⟨Z3325,(R Z6538 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4658 u56 56) u120 120),Z7770,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z5852,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R Z6730 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4130,Z7054,Z88⟩,⟨(R u93 Z1082 93),Z5154,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R Z5565 u103 103),Z1996,Z1996⟩,⟨(R Z2839 u103 103),(R Z6126 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z305 8),Z4296,Z7311,(R u8 Z305 8)⟩,⟨Z1322,(R (R Z5260 u96 96) u103 103),Z1322,Z1322⟩,⟨(R u44 Z2259 44),(R Z5684 u103 103),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u123 123),Z6368,(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4531 u96 96),Z7597,(R u76 Z545 76)⟩,⟨Z1500,(R (R Z5359 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2424 109),Z5777,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3424,Z6578,Z3424,Z3424⟩⟩,⟨⟨Z921,(R (R Z4696 u56 56) u120 120),Z7809,Z921⟩,⟨(R Z1817 u103 103),(R Z5462 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z5935,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3725,(R Z6778 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,Z7099,(R u65 Z126 65)⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5598 u96 96),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2970,(R Z6168 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4340 u103 103),Z7362,(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1356 u92 92),(R Z5285 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5712 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z6416,Z3205,Z3205⟩⟩,⟨⟨Z618,(R (R Z4573 u56 56) u120 120),(R Z7699 u92 92),Z618⟩,⟨(R u93 Z1536 93),(R Z5382 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2496 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3489,Z6618,Z3489,Z3489⟩⟩,⟨⟨Z960,Z4724,Z960,Z960⟩,⟨(R u44 Z1836 44),(R Z5485 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2670,Z5994,Z2670,Z2670⟩,⟨Z3767,(R Z6839 u98 98),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,Z6892,(R u65 Z24 65)⟩,⟨Z997,(R (R Z5098 u56 56) u120 120),Z997,Z997⟩,⟨Z1936,Z5522,Z1936,Z1936⟩,⟨(R Z2757 u56 56),Z6046,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4224 u103 103),(R Z7151 u64 64),(R u1 Z213 1)⟩,⟨(R Z1195 u88 88),Z5215,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5633,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2998,Z6220,Z2998,Z2998⟩⟩,⟨⟨(R Z480 u12 12),Z4432,(R Z7523 u98 98),(R Z480 u12 12)⟩,⟨Z1420,Z5313,Z1420,Z1420⟩,⟨(R u45 Z2338 45),(R Z5735 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3311 u120 120),(R Z6512 u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z7743 u98 98),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5837 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,(R Z6683 u123 123),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7001,(R u1 Z41 1)⟩,⟨Z1031,Z5136,Z1031,Z1031⟩,⟨(R Z1972 u98 98),(R Z5543 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2802,Z6086,Z2802,Z2802⟩⟩,⟨⟨Z290,Z4251,(R Z7251 u98 98),Z290⟩,⟨(R u29 Z1255 29),Z5233,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z5662 u96 96),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3056,Z6278,Z3056,Z3056⟩⟩,⟨⟨Z510,(R (R Z4498 u56 56) u120 120),(R Z7565 u64 64),Z510⟩,⟨(R u93 Z1488 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z5760,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R Z6548 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4664,(R Z7774 u123 123),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,Z5445,Z1770,Z1770⟩,⟨(R u49 Z2577 49),(R (R Z5858 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,(R Z6738 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,Z7060,(R u1 Z92 1)⟩,⟨(R u24 Z1096 24),Z5162,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2002,Z5571,Z2002,Z2002⟩,⟨(R u113 Z2928 113),(R Z6132 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z320,(R (R Z4300 u56 56) u120 120),(R Z7319 u64 64),Z320⟩,⟨Z1329,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1329,Z1329⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5689 u56 56) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6382,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z550,(R (R (R Z4539 u56 56) u96 96) u120 120),Z7607,Z550⟩,⟨(R u29 Z1504 29),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5785 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,Z6586,Z3452,Z3452⟩⟩,⟨⟨Z925,Z4706,(R Z7816 u64 64),Z925⟩,⟨Z1821,Z5468,Z1821,Z1821⟩,⟨Z2648,Z5960,Z2648,Z2648⟩,⟨Z3732,(R Z6805 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4180,(R Z7120 u92 92),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R (R Z5189 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6180,Z2978,Z2978⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4353 u56 56) u120 120),(R Z7376 u64 64),(R u8 Z366 8)⟩,⟨Z1360,(R Z5290 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z5716 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6428,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4584,(R Z7706 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5387,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z5814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z6625 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z970,(R Z5062 u96 96),Z970,Z970⟩,⟨Z1854,(R (R Z5490 u56 56) u120 120),Z1854,Z1854⟩,⟨(R Z2677 u120 120),Z6006,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3793,(R (R Z6847 u64 64) u98 98),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z6918,(R u65 Z28 65)⟩,⟨(R u24 Z1001 24),Z5106,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,(R (R Z5528 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2777,(R Z6058 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z4230,(R Z7171 u64 64),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),Z5220,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5639 u56 56) u120 120),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3009,Z6240,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4454 u56 56) u120 120),Z7531,(R u76 Z489 76)⟩,⟨Z1428,Z5317,Z1428,Z1428⟩,⟨(R u109 Z2358 109),(R Z5740 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z6524 u92 92),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4640 u103 103),(R (R Z7747 u64 64) u98 98),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5427 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z5842,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3618,(R Z6696 u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7014 u123 123),(R u1 Z45 1)⟩,⟨(R Z1039 u92 92),(R (R Z5140 u96 96) u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1976 u98 98),Z5550,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2810 u56 56),(R Z6096 u123 123),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4260,(R Z7271 u64 64),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z5238,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2244 44),Z5671,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3066 44),(R Z6288 u123 123),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z534 u12 12),Z4508,(R Z7580 u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1492 93),Z5345,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2396 45),(R Z5766 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3355,(R Z6556 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z883,(R (R Z4679 u56 56) u120 120),Z7788,Z883⟩,⟨Z1799,Z5452,Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3672,(R Z6747 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R Z7084 u92 92),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),(R Z5171 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u8 Z2037 8),Z5578,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2952,Z6146,Z2952,Z2952⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4316,(R Z7344 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨Z1342,Z5275,Z1342,Z1342⟩,⟨(R u45 Z2303 45),(R (R Z5698 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,Z6392,Z3158,Z3158⟩⟩,⟨⟨Z557,(R Z4548 u96 96),(R Z7622 u64 64),Z557⟩,⟨(R u29 Z1508 29),Z5373,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,(R Z5793 u103 103),Z2475,Z2475⟩,⟨Z3458,(R Z6598 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z931,(R (R Z4711 u56 56) u120 120),(R (R Z7842 u64 64) u123 123),Z931⟩,⟨(R u44 Z1827 44),Z5474,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2652,Z5974,Z2652,Z2652⟩,⟨Z3741,Z6810,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4194,(R (R Z7127 u64 64) u92 92),(R Z165 u12 12)⟩,⟨(R u24 Z1151 24),Z5193,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2121 109),Z5610,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2985,(R Z6192 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z406,Z4376,(R Z7390 u123 123),Z406⟩,⟨Z1376,Z5296,Z1376,Z1376⟩,⟨(R u109 Z2325 109),(R Z5722 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),Z6436,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4596,(R (R Z7722 u64 64) u92 92),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),Z5397,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z5820 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z6656,Z3505,Z3505⟩⟩,⟨⟨Z981,Z5073,Z981,Z981⟩,⟨(R Z1867 u98 98),(R (R Z5495 u56 56) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2682 49),Z6014,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,Z6857,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37063 ok37063)
